module

public import Mathlib

/-!
# Square-Slice Upper Bound for Complex 3-Tensor Rank

Lean 4 formalization of the Atkinson-Stephens (1979) / Bruzda-Friedland-Życzkowski (2024)
upper bound that every complex $m \times n \times n$ tensor ($m, n \ge 3$) has CP rank
at most $\lfloor (m + 1) n / 2 \rfloor$.

Upstream:
https://github.com/google-deepmind/formal-conjectures/blob/017f9f77ee753c7a00de0171c9f73a19832b4e89/FormalConjectures/Arxiv/0805.3777/TensorRank.lean
-/

@[expose] public section

namespace Arxiv.Arxiv0805_3777

section Helpers

open Matrix Polynomial BigOperators

/-! ### Part 1: Holor–Matrix Rank-1 Bridge -/

/-- A rank-at-most-1 matrix $u v^T$. -/
private def rankOneMat {n : ℕ} (u v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => u i * v j

/-- Convert a vector `Fin d → ℂ` to a 1-dimensional `Holor ℂ [d]`. -/
private def holorVec {d : ℕ} (w : Fin d → ℂ) : Holor ℂ [d] :=
  fun ⟨is, h⟩ =>
    match is, h with
    | [i], h => w ⟨i, (List.forall₂_cons.mp h).1⟩
    | [], h => absurd h (by simp)
    | _ :: _ :: _, h => absurd h (by simp)

/-- The constant 1 zero-dimensional holor. -/
private def holorOne : Holor ℂ [] := fun _ => 1

private lemma holor_rank1_cprankMax1 {m n : ℕ} (a : Fin m → ℂ) (u v : Fin n → ℂ) :
    Holor.CPRankMax1 (Holor.mul (holorVec a)
      (Holor.mul (holorVec u) (Holor.mul (holorVec v) holorOne))) :=
  Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
    (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))

private lemma holor_rank1_apply {m n : ℕ} (a : Fin m → ℂ) (u v : Fin n → ℂ)
    (k : Fin m) (i j : Fin n)
    (h : List.Forall₂ (· < ·) [k.1, i.1, j.1] [m, n, n]) :
    Holor.mul (holorVec a) (Holor.mul (holorVec u) (Holor.mul (holorVec v) holorOne))
      ⟨[k.1, i.1, j.1], h⟩ = a k * (u i * v j) := by
  simp [Holor.mul, HolorIndex.take, HolorIndex.drop, holorVec, holorOne]

/-- Extract the `m` square `n × n` slices of a 3-tensor `T : Holor ℂ [m, n, n]`. -/
private def tensorSlices {m n : ℕ} (T : Holor ℂ [m, n, n]) :
    Fin m → Matrix (Fin n) (Fin n) ℂ :=
  fun k => Matrix.of fun i j =>
    T ⟨[k.1, i.1, j.1],
      List.Forall₂.cons k.2 (List.Forall₂.cons i.2 (List.Forall₂.cons j.2 List.Forall₂.nil))⟩

/-- A family of `m` matrices is spanned by `r` rank-1 matrices. -/
private def HasRankOneSpan {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (r : ℕ) : Prop :=
  ∃ (u v : Fin r → Fin n → ℂ) (c : Fin m → Fin r → ℂ),
    ∀ k, A k = ∑ s : Fin r, c k s • rankOneMat (u s) (v s)

private lemma holor_sum_apply {ds : List ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Holor ℂ ds) (idx : HolorIndex ds) :
    (∑ s ∈ S, f s) idx = ∑ s ∈ S, f s idx := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congr_arg (f a idx + ·) ih

private lemma cprank_le_of_hasRankOneSpan {m n r : ℕ} (T : Holor ℂ [m, n, n])
    (h : HasRankOneSpan (tensorSlices T) r) : T.cprank ≤ r := by
  rcases h with ⟨u, v, c, hA⟩
  let g : Fin r → Holor ℂ [m, n, n] := fun s =>
    Holor.mul (holorVec (fun k => c k s))
      (Holor.mul (holorVec (u s)) (Holor.mul (holorVec (v s)) holorOne))
  have hT : T = ∑ s : Fin r, g s := by
    funext ⟨is, his⟩
    rcases is with _ | ⟨k, _ | ⟨i, _ | ⟨j, _ | _⟩⟩⟩
    · cases his
    · cases his; rename_i h1 h2; cases h2
    · cases his; rename_i h1 h2; cases h2; rename_i h3 h4; cases h4
    · cases his; rename_i hk h2; cases h2; rename_i hi h3; cases h3; rename_i hj h4
      have hval := congr_arg (fun M => M ⟨i, hi⟩ ⟨j, hj⟩) (hA ⟨k, hk⟩)
      simp only [tensorSlices, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, rankOneMat] at hval
      rw [hval]
      symm
      exact (holor_sum_apply Finset.univ g _).trans
        (Finset.sum_congr rfl fun s _ =>
          holor_rank1_apply (fun k => c k s) (u s) (v s) ⟨k, hk⟩ ⟨i, hi⟩ ⟨j, hj⟩ _)
    · cases his; rename_i h1 h2; cases h2; rename_i h3 h4; cases h4; rename_i h5 h6; cases h6
  have hmax : Holor.CPRankMax r T := by
    rw [hT]
    have h1 := Holor.cprankMax_sum (Finset.univ : Finset (Fin r)) g
      (fun s _ => Holor.cprankMax_1 (holor_rank1_cprankMax1 _ _ _))
    simpa using h1
  let _ := Classical.decPred fun k : ℕ => Holor.CPRankMax k T
  exact Nat.find_min' _ hmax

private lemma mul_rankOneMat_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    P * rankOneMat u v * Q = rankOneMat (P.mulVec u) (Q.transpose.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  calc ∑ x, (∑ y, P i y * (u y * v x)) * Q x j
      = ∑ x, (∑ y, P i y * u y) * (v x * Q x j) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ = (∑ y, P i y * u y) * ∑ x, Q x j * v x := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => by ring

private lemma hasRankOneSpan_of_equiv {m n r : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P) (hQ : IsUnit Q)
    (h : HasRankOneSpan (fun k => P * A k * Q) r) : HasRankOneSpan A r := by
  rcases hP with ⟨uP, rfl⟩
  rcases hQ with ⟨uQ, rfl⟩
  rcases h with ⟨u, v, c, hA⟩
  refine ⟨fun s => (↑uP⁻¹ : Matrix _ _ ℂ).mulVec (u s),
          fun s => (↑uQ⁻¹ : Matrix _ _ ℂ).transpose.mulVec (v s), c, ?_⟩
  intro k
  have hk := congr_arg (fun M => (↑uP⁻¹ : Matrix _ _ ℂ) * M * (↑uQ⁻¹ : Matrix _ _ ℂ)) (hA k)
  have hlhs : (↑uP⁻¹ : Matrix _ _ ℂ) * ((↑uP : Matrix _ _ ℂ) * A k * (↑uQ : Matrix _ _ ℂ)) *
      (↑uQ⁻¹ : Matrix _ _ ℂ) = A k := by
    simp [Matrix.mul_assoc]
  rw [hlhs] at hk
  rw [hk, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_rankOneMat_mul]

private lemma diagonal_eq_sum_rankOne {n : ℕ} (d : Fin n → ℂ) :
    Matrix.diagonal d =
      ∑ i : Fin n, d i • rankOneMat (Pi.single i (1 : ℂ)) (Pi.single i (1 : ℂ)) := by
  ext a b
  simp only [Matrix.diagonal, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    rankOneMat]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia
      simp [Pi.single_eq_of_ne (Ne.symm hia)]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hab, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hia : a = i
    · subst hia
      simp [Pi.single_eq_of_ne (Ne.symm hab)]
    · simp [Pi.single_eq_of_ne hia]

/-! ### Part 2: Diagonalizability from Separable Charpoly & Simultaneous Diagonalization Modulo Diagonals -/

/-- A matrix `M` over `ℂ` whose characteristic polynomial is separable is diagonalizable. -/
private lemma exists_diag_of_charpoly_separable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hsep : M.charpoly.Separable) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ),
      IsUnit P ∧ P * M * P⁻¹ = Matrix.diagonal d := by
  have hdeg : M.charpoly.natDegree = n := by simp [M.charpoly_natDegree_eq_dim]
  have hmonic : M.charpoly.Monic := M.charpoly_monic
  have hcard : M.charpoly.roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits M.charpoly)]
    exact hdeg
  have hnodup : M.charpoly.roots.Nodup := Polynomial.nodup_roots hsep
  let e : Fin n ≃ {x // x ∈ M.charpoly.roots.toFinset} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcard])
  let lam : Fin n → ℂ := fun i => (e i).1
  have hlam_inj : Function.Injective lam := fun i j hij => e.injective (Subtype.ext hij)
  have hlam_root : ∀ i, M.charpoly.IsRoot (lam i) := fun i =>
    (Polynomial.mem_roots hmonic.ne_zero).mp (Multiset.mem_toFinset.mp (e i).2)
  have hex_vec : ∀ i, ∃ v : Fin n → ℂ, v ≠ 0 ∧ M.mulVec v = lam i • v := by
    intro i
    have hdet : (lam i • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0 := by
      have hr := hlam_root i
      rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hr
      simpa [Matrix.smul_one_eq_diagonal] using hr
    obtain ⟨v, hv0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
    exact hker.symm
  choose v hv0 hveig using hex_vec
  have hli_finset : ∀ (T : Finset (Fin n)) (c : Fin n → ℂ),
      (∑ i ∈ T, c i • v i = 0) → ∀ i ∈ T, c i = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _ i hi; exact absurd hi (Finset.notMem_empty i)
    | insert a s ha ih =>
      intro c hsum
      rw [Finset.sum_insert ha] at hsum
      have hMsum : M.mulVec (c a • v a + ∑ i ∈ s, c i • v i) = 0 := by
        rw [hsum, Matrix.mulVec_zero]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hveig a, Matrix.mulVec_sum] at hMsum
      have hsub : ∑ i ∈ s, ((lam i - lam a) * c i) • v i = 0 := by
        have h1 : lam a • (c a • v a + ∑ i ∈ s, c i • v i) = 0 := by rw [hsum, smul_zero]
        rw [smul_add, Finset.smul_sum] at h1
        have h2 : (c a • (lam a • v a) + ∑ i ∈ s, M.mulVec (c i • v i)) -
            (lam a • c a • v a + ∑ i ∈ s, lam a • c i • v i) = 0 := by
          rw [hMsum, h1, sub_zero]
        have h3 : c a • lam a • v a = lam a • c a • v a := by rw [smul_comm]
        rw [h3, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at h2
        rw [← h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, hveig i, smul_comm (c i), sub_mul, sub_smul, mul_smul, mul_smul]
      have hs0 := ih (fun i => (lam i - lam a) * c i) hsub
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · have hc_s : ∀ j ∈ s, c j = 0 := fun j hj => by
          have h := hs0 j hj
          have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr (fun heq => ha (hlam_inj heq ▸ hj))
          exact (mul_eq_zero.mp h).resolve_left hne
        have hs_zero : ∑ x ∈ s, c x • v x = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hc_s j hj, zero_smul]
        have hca : c i • v i = 0 := by simpa [hs_zero] using hsum
        exact (smul_eq_zero.mp hca).resolve_right (hv0 i)
      · have h := hs0 i his
        have hne : lam i - lam a ≠ 0 := sub_ne_zero.mpr (fun heq => ha (hlam_inj heq ▸ his))
        exact (mul_eq_zero.mp h).resolve_left hne
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => v j i
  have hQ_det : Q.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hQc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ j : Fin n, c j • v j = 0 := by
      ext i
      have hi := congr_fun hQc i
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      convert hi using 2 with j
      ring
    have hall := hli_finset Finset.univ c hsum
    apply hc0
    ext j
    exact hall j (Finset.mem_univ j)
  have hQ_unit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hQ_det)
  have hMQ : M * Q = Q * Matrix.diagonal lam := by
    ext i j
    have hij := congr_fun (hveig j) i
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q, Matrix.of_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul] at hij ⊢
    rw [hij, mul_comm]
  refine ⟨Q⁻¹, lam, (Matrix.isUnit_iff_isUnit_det Q⁻¹).mpr (by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hQ_det)), ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det), Matrix.mul_assoc, hMQ,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ_det), Matrix.one_mul]

/-- The `(2n - 1) × (2n - 1)` Sylvester matrix of `f` and `f'` for a polynomial of degree `n`. -/
private noncomputable def sylMat {R : Type*} [CommRing R] (n : ℕ) (f : Polynomial R) :
    Matrix (Fin (n - 1) ⊕ Fin n) (Fin (n - 1) ⊕ Fin n) R :=
  Matrix.of fun r c =>
    let idx := (finSumFinEquiv r).1
    match c with
    | Sum.inl j => if j.1 ≤ idx then f.coeff (idx - j.1) else 0
    | Sum.inr k => if k.1 ≤ idx then (Polynomial.derivative f).coeff (idx - k.1) else 0

private lemma sylMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
    (f : Polynomial R) :
    sylMat n (f.map φ) = (sylMat n f).map φ := by
  ext r c
  cases c with
  | inl j =>
    simp only [sylMat, Matrix.of_apply, Matrix.map_apply]
    split_ifs <;> simp [Polynomial.coeff_map]
  | inr k =>
    simp only [sylMat, Matrix.of_apply, Matrix.map_apply]
    split_ifs <;> simp [Polynomial.derivative_map, Polynomial.coeff_map]

private lemma coeff_finset_sum {ι : Type*} (S : Finset ι) (g : ι → Polynomial ℂ) (m : ℕ) :
    (∑ i ∈ S, g i).coeff m = ∑ i ∈ S, (g i).coeff m :=
  map_sum (Polynomial.lcoeff ℂ m) g S

private lemma sylMat_mulVec_eq_coeff {n : ℕ} (f : Polynomial ℂ) (v : Fin (n - 1) ⊕ Fin n → ℂ)
    (r : Fin (n - 1) ⊕ Fin n) :
    (sylMat n f).mulVec v r =
      ((∑ j : Fin (n - 1), C (v (Sum.inl j)) * X ^ j.1) * f +
       (∑ k : Fin n, C (v (Sum.inr k)) * X ^ k.1) * Polynomial.derivative f).coeff
        (finSumFinEquiv r).1 := by
  simp only [Matrix.mulVec, dotProduct, sylMat, Matrix.of_apply, Fintype.sum_sum_type,
    Polynomial.coeff_add, Finset.sum_mul, coeff_finset_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul'] <;>
    split_ifs <;> ring

private lemma sylMat_det_ne_zero_iff_separable {n : ℕ} (hn : 1 ≤ n) (f : Polynomial ℂ)
    (hmonic : f.Monic) (hdeg : f.natDegree = n) :
    (sylMat n f).det ≠ 0 ↔ f.Separable := by
  have hf0 : f ≠ 0 := hmonic.ne_zero
  have hpoly_deg : ∀ {k : ℕ} (a : Fin k → ℂ),
      (∑ j : Fin k, C (a j) * X ^ j.1).natDegree < k ∨
      (∑ j : Fin k, C (a j) * X ^ j.1) = 0 := by
    intro k a
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inr (by simp)
    · by_cases h0 : (∑ j : Fin k, C (a j) * X ^ j.1) = 0
      · exact Or.inr h0
      · left
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨Nat.pos_of_ne_zero hk0, fun j _ => ?_⟩
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt j.2
  constructor
  · intro hdet
    have hu : IsUnit (sylMat n f).det := isUnit_iff_ne_zero.mpr hdet
    let e0 : Fin (n - 1) ⊕ Fin n := finSumFinEquiv.symm ⟨0, by omega⟩
    let w : Fin (n - 1) ⊕ Fin n → ℂ := Pi.single e0 1
    let v := (sylMat n f)⁻¹.mulVec w
    have hmv : (sylMat n f).mulVec v = w := by
      simp [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]
    let p : Polynomial ℂ := ∑ j : Fin (n - 1), C (v (Sum.inl j)) * X ^ j.1
    let q : Polynomial ℂ := ∑ k : Fin n, C (v (Sum.inr k)) * X ^ k.1
    have hp_deg : p.natDegree < n - 1 ∨ p = 0 := hpoly_deg (fun j => v (Sum.inl j))
    have hq_deg : q.natDegree < n ∨ q = 0 := hpoly_deg (fun k => v (Sum.inr k))
    have hcomb_eq : p * f + q * Polynomial.derivative f = 1 := by
      ext m
      by_cases hm : m < n - 1 + n
      · let r : Fin (n - 1) ⊕ Fin n := finSumFinEquiv.symm ⟨m, hm⟩
        have hr : (finSumFinEquiv r).1 = m := by simp [r]
        have h1 := sylMat_mulVec_eq_coeff f v r
        rw [hr, hmv] at h1
        rw [← h1]
        simp only [w, e0]
        by_cases hm0 : m = 0
        · subst hm0
          simp [r]
        · have hrne : r ≠ finSumFinEquiv.symm ⟨0, by omega⟩ := by
            intro heq
            have := congr_arg (fun x => (finSumFinEquiv x).1) heq
            simp [r] at this
            exact hm0 this
          simp [Pi.single_eq_of_ne hrne, Polynomial.coeff_one, hm0]
      · push Not at hm
        rw [Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega), Polynomial.coeff_add]
        have hpf : (p * f).coeff m = 0 := by
          rcases hp_deg with hpd | hp0'
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
          · rw [hp0', zero_mul, Polynomial.coeff_zero]
        have hqf : (q * Polynomial.derivative f).coeff m = 0 := by
          rcases hq_deg with hqd | hq0'
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hdf : (Polynomial.derivative f).natDegree ≤ n - 1 := by
              have := Polynomial.natDegree_derivative_le f
              omega
            exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
          · rw [hq0', zero_mul, Polynomial.coeff_zero]
        rw [hpf, hqf, add_zero]
    exact ⟨p, q, hcomb_eq⟩
  · intro hsep hdet
    obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let p : Polynomial ℂ := ∑ j : Fin (n - 1), C (v (Sum.inl j)) * X ^ j.1
    let q : Polynomial ℂ := ∑ k : Fin n, C (v (Sum.inr k)) * X ^ k.1
    have hp_deg : p.natDegree < n - 1 ∨ p = 0 := hpoly_deg (fun j => v (Sum.inl j))
    have hq_deg : q.natDegree < n ∨ q = 0 := hpoly_deg (fun k => v (Sum.inr k))
    have hcomb0 : p * f + q * Polynomial.derivative f = 0 := by
      ext m
      rw [Polynomial.coeff_zero]
      by_cases hm : m < n - 1 + n
      · let r : Fin (n - 1) ⊕ Fin n := finSumFinEquiv.symm ⟨m, hm⟩
        have hr : (finSumFinEquiv r).1 = m := by simp [r]
        have h1 := sylMat_mulVec_eq_coeff f v r
        rw [hr, hmv] at h1
        exact h1.symm
      · push Not at hm
        rw [Polynomial.coeff_add]
        have hpf : (p * f).coeff m = 0 := by
          rcases hp_deg with hpd | hp0'
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
          · rw [hp0', zero_mul, Polynomial.coeff_zero]
        have hqf : (q * Polynomial.derivative f).coeff m = 0 := by
          rcases hq_deg with hqd | hq0'
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hdf : (Polynomial.derivative f).natDegree ≤ n - 1 := by
              have := Polynomial.natDegree_derivative_le f
              omega
            exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
          · rw [hq0', zero_mul, Polynomial.coeff_zero]
        rw [hpf, hqf, add_zero]
    have hdvd : f ∣ q * Polynomial.derivative f := ⟨-p, by
      have := eq_neg_of_add_eq_zero_right hcomb0
      linear_combination this⟩
    have hfq : f ∣ q := hsep.dvd_of_dvd_mul_right hdvd
    have hq0 : q = 0 := by
      by_contra hqne
      have hle := Polynomial.natDegree_le_of_dvd hfq hqne
      rcases hq_deg with hqd | hq0'
      · omega
      · exact hqne hq0'
    have hp0 : p = 0 := by
      rw [hq0, zero_mul, add_zero] at hcomb0
      exact (mul_eq_zero.mp hcomb0).resolve_right hf0
    apply hv0
    funext c
    cases c with
    | inl j =>
      have hc := congr_arg (fun g => g.coeff j.1) hp0
      rw [show p.coeff j.1 = ∑ j' : Fin (n - 1), (C (v (Sum.inl j')) * X ^ j'.1).coeff j.1 from
        coeff_finset_sum _ _ _, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single j] at hc
      · simpa [Polynomial.coeff_C_mul_X_pow] using hc
      · intro j' _ hne
        simp [Fin.val_ne_of_ne (Ne.symm hne)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    | inr k =>
      have hc := congr_arg (fun g => g.coeff k.1) hq0
      rw [show q.coeff k.1 = ∑ k' : Fin n, (C (v (Sum.inr k')) * X ^ k'.1).coeff k.1 from
        coeff_finset_sum _ _ _, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single k] at hc
      · simpa [Polynomial.coeff_C_mul_X_pow] using hc
      · intro k' _ hne
        simp [Fin.val_ne_of_ne (Ne.symm hne)]
      · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Simultaneous diagonalization modulo diagonals: any two `n × n` complex matrices `X, Y`
can be written as diagonal matrices plus a linear combination of `n` common rank-1 matrices. -/
private lemma exists_diag_simul_diag {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (dX dY : Fin n → ℂ) (u v : Fin n → Fin n → ℂ) (cX cY : Fin n → ℂ),
      X = Matrix.diagonal dX + ∑ t : Fin n, cX t • rankOneMat (u t) (v t) ∧
      Y = Matrix.diagonal dY + ∑ t : Fin n, cY t • rankOneMat (u t) (v t) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨0, 0, 0, 0, 0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i : Fin n => (i.1 : ℂ))
  let A_poly : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    1 + (Polynomial.X : Polynomial ℂ) • X.map Polynomial.C
  let B_poly : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    D.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • Y.map Polynomial.C
  let M_poly : Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.adjugate A_poly * B_poly
  let ev0 : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom 0
  have hA0 : A_poly.map ev0 = 1 := by
    ext i j
    simp only [A_poly, ev0, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, zero_mul, add_zero]
    split_ifs <;> simp
  have hB0 : B_poly.map ev0 = D := by
    ext i j
    simp [B_poly, ev0]
  have hM0 : M_poly.map ev0 = D := by
    change ev0.mapMatrix M_poly = D
    simp only [M_poly, map_mul, RingHom.map_adjugate]
    change (A_poly.map ev0).adjugate * B_poly.map ev0 = D
    rw [hA0, Matrix.adjugate_one, hB0, Matrix.one_mul]
  let P_poly : Polynomial ℂ :=
    Polynomial.X * A_poly.det * (sylMat n M_poly.charpoly).det
  have hP_eval0_factor : A_poly.det.eval 0 = 1 := by
    have h1 : ev0 A_poly.det = (A_poly.map ev0).det := RingHom.map_det ev0 A_poly
    rw [hA0, Matrix.det_one] at h1
    exact h1
  have hD_sep : D.charpoly.Separable := by
    have hD_cp : D.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (i.1 : ℂ)) := by
      rw [Matrix.charpoly_diagonal]
    rw [hD_cp]
    refine Polynomial.separable_prod_X_sub_C_iff.mpr ?_
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  have hSyl0 : ((sylMat n M_poly.charpoly).det).eval 0 ≠ 0 := by
    have h1 : ev0 (sylMat n M_poly.charpoly).det = (sylMat n (M_poly.charpoly.map ev0)).det := by
      rw [sylMat_map]
      exact RingHom.map_det ev0 (sylMat n M_poly.charpoly)
    have h2 : M_poly.charpoly.map ev0 = (M_poly.map ev0).charpoly :=
      (Matrix.charpoly_map M_poly ev0).symm
    rw [show ((sylMat n M_poly.charpoly).det).eval 0 = ev0 (sylMat n M_poly.charpoly).det from rfl,
      h1, h2, hM0]
    exact (sylMat_det_ne_zero_iff_separable hn1 D.charpoly D.charpoly_monic
      (by simp [D.charpoly_natDegree_eq_dim])).mpr hD_sep
  have hP_ne0 : P_poly ≠ 0 := by
    intro h0
    have h1 : (A_poly.det * (sylMat n M_poly.charpoly).det) = 0 := by
      have : Polynomial.X * (A_poly.det * (sylMat n M_poly.charpoly).det) = 0 := by
        simpa [P_poly, mul_assoc] using h0
      exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
    have h2 := congr_arg (Polynomial.eval 0) h1
    simp only [Polynomial.eval_mul, hP_eval0_factor, one_mul, Polynomial.eval_zero] at h2
    exact hSyl0 h2
  -- Pick s₀ : ℂ such that P_poly.eval s₀ ≠ 0.
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℂ, P_poly.eval s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP_ne0 (Polynomial.funext fun s => by simp [hall s])
  simp only [P_poly, Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at hs₀
  rcases hs₀ with ⟨⟨hs₀_ne, hdetA_ne⟩, hSyl_ne⟩
  let evs : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom s₀
  let A₀ : Matrix (Fin n) (Fin n) ℂ := 1 + s₀ • X
  let B₀ : Matrix (Fin n) (Fin n) ℂ := D + s₀ • Y
  have hAs : A_poly.map evs = A₀ := by
    ext i j
    simp only [A_poly, A₀, evs, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    split_ifs <;> simp
  have hBs : B_poly.map evs = B₀ := by
    ext i j
    simp only [B_poly, B₀, evs, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
  have hdetA₀ : A₀.det ≠ 0 := by
    have h1 : evs A_poly.det = (A_poly.map evs).det := RingHom.map_det evs A_poly
    rw [hAs] at h1
    rw [← h1]
    exact hdetA_ne
  let M₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.adjugate A₀ * B₀
  have hMs : M_poly.map evs = M₀ := by
    change evs.mapMatrix M_poly = M₀
    simp only [M_poly, map_mul, RingHom.map_adjugate]
    change (A_poly.map evs).adjugate * B_poly.map evs = M₀
    rw [hAs, hBs]
  have hM₀_sep : M₀.charpoly.Separable := by
    have h1 : evs (sylMat n M_poly.charpoly).det = (sylMat n M₀.charpoly).det := by
      have h2 : evs (sylMat n M_poly.charpoly).det = ((sylMat n M_poly.charpoly).map evs).det :=
        RingHom.map_det evs (sylMat n M_poly.charpoly)
      rw [h2, ← sylMat_map, ← Matrix.charpoly_map M_poly evs, hMs]
    apply (sylMat_det_ne_zero_iff_separable hn1 M₀.charpoly M₀.charpoly_monic
      (by simp [M₀.charpoly_natDegree_eq_dim])).mp
    rw [← h1]
    exact hSyl_ne
  obtain ⟨P, d, hP_unit, hPM⟩ := exists_diag_of_charpoly_separable M₀ hM₀_sep
  -- Since M₀ = det(A₀) • (A₀⁻¹ * B₀), we have P * (A₀⁻¹ * B₀) * P⁻¹ = diagonal (det(A₀)⁻¹ • d).
  have hA₀_unit : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hdetA₀
  have hA₀_inv : Matrix.adjugate A₀ = A₀.det • A₀⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hdetA₀, one_smul]
  have hB₀_eq : B₀ = A₀ * P⁻¹ * Matrix.diagonal (fun i => A₀.det⁻¹ * d i) * P := by
    have h1 : P * (A₀⁻¹ * B₀) * P⁻¹ = Matrix.diagonal (fun i => A₀.det⁻¹ * d i) := by
      have h2 : M₀ = A₀.det • (A₀⁻¹ * B₀) := by rw [← Matrix.smul_mul, ← hA₀_inv]
      have h3 := congr_arg (fun Z => A₀.det⁻¹ • Z) hPM
      rw [h2, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hdetA₀, one_smul] at h3
      rw [h3]
      ext i j; simp [Matrix.diagonal_apply]
    have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
    have hconj : P⁻¹ * (P * (A₀⁻¹ * B₀) * P⁻¹) * P = A₀⁻¹ * B₀ := by
      calc P⁻¹ * (P * (A₀⁻¹ * B₀) * P⁻¹) * P
          = (P⁻¹ * P) * (A₀⁻¹ * B₀) * (P⁻¹ * P) := by simp [Matrix.mul_assoc]
        _ = A₀⁻¹ * B₀ := by rw [Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul, Matrix.mul_one]
    calc B₀ = A₀ * (A₀⁻¹ * B₀) := by
            rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA₀_unit, Matrix.one_mul]
      _ = A₀ * (P⁻¹ * (P * (A₀⁻¹ * B₀) * P⁻¹) * P) := by rw [hconj]
      _ = A₀ * P⁻¹ * Matrix.diagonal (fun i => A₀.det⁻¹ * d i) * P := by
            rw [h1]; simp [Matrix.mul_assoc]
  have hA₀_eq : A₀ = A₀ * P⁻¹ * Matrix.diagonal (fun _ => (1 : ℂ)) * P := by
    have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
    simp [Matrix.diagonal_one, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet]
  let L : Matrix (Fin n) (Fin n) ℂ := A₀ * P⁻¹
  let u : Fin n → Fin n → ℂ := fun t => L.mulVec (Pi.single t 1)
  let v : Fin n → Fin n → ℂ := fun t => P.transpose.mulVec (Pi.single t 1)
  refine ⟨fun _ => -s₀⁻¹, fun i => -s₀⁻¹ * (i.1 : ℂ), u, v,
          fun _ => s₀⁻¹, fun t => s₀⁻¹ * (A₀.det⁻¹ * d t), ?_, ?_⟩
  · have hX : X = s₀⁻¹ • (A₀ - 1) := by
      simp [A₀, smul_smul, inv_mul_cancel₀ hs₀_ne]
    rw [hX, smul_sub, sub_eq_add_neg, add_comm]
    congr 1
    · ext i j
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      split_ifs <;> simp
    · rw [hA₀_eq, diagonal_eq_sum_rankOne, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_rankOneMat_mul, one_smul]
  · have hY : Y = s₀⁻¹ • (B₀ - D) := by
      simp [B₀, smul_smul, inv_mul_cancel₀ hs₀_ne]
    rw [hY, smul_sub, sub_eq_add_neg, add_comm]
    congr 1
    · ext i j
      simp only [D, Matrix.neg_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    · rw [hB₀_eq, diagonal_eq_sum_rankOne, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_rankOneMat_mul, smul_smul]

/-! ### Part 3: `HasDiagPlusExtra`, DFT Orthogonality, and Regular Pencils -/

/-- A pair `(A, B)` of `n × n` matrices is strictly equivalent (`P * · * Q`) to matrices
in the span of the `n` diagonal rank-1 matrices plus `s` extra rank-1 matrices. -/
private def HasDiagPlusExtra {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (s : ℕ) : Prop :=
  ∃ (P Q : Matrix (Fin n) (Fin n) ℂ), IsUnit P ∧ IsUnit Q ∧
    ∃ (u v : Fin s → Fin n → ℂ) (dA dB : Fin n → ℂ) (cA cB : Fin s → ℂ),
      P * A * Q = Matrix.diagonal dA + ∑ t : Fin s, cA t • rankOneMat (u t) (v t) ∧
      P * B * Q = Matrix.diagonal dB + ∑ t : Fin s, cB t • rankOneMat (u t) (v t)

private lemma sum_fin_pad {M : Type*} [AddCommMonoid M] {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (f : Fin s₁ → M) :
    (∑ t : Fin s₂, if ht : t.1 < s₁ then f ⟨t.1, ht⟩ else 0) = ∑ t : Fin s₁, f t := by
  have h1 : (∑ t : Fin s₂, if ht : t.1 < s₁ then f ⟨t.1, ht⟩ else 0) =
      ∑ t ∈ (Finset.univ : Finset (Fin s₂)).filter (fun t => t.1 < s₁),
        if ht : t.1 < s₁ then f ⟨t.1, ht⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
  rw [h1]
  refine Finset.sum_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))
    (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hs⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun t ht => by simp [(Finset.mem_filter.mp ht).2])

private lemma hasDiagPlusExtra_mono {n s₁ s₂ : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hs : s₁ ≤ s₂) (h : HasDiagPlusExtra A B s₁) : HasDiagPlusExtra A B s₂ := by
  rcases h with ⟨P, Q, hP, hQ, u, v, dA, dB, cA, cB, hA, hB⟩
  refine ⟨P, Q, hP, hQ,
    fun t => if ht : t.1 < s₁ then u ⟨t.1, ht⟩ else 0,
    fun t => if ht : t.1 < s₁ then v ⟨t.1, ht⟩ else 0,
    dA, dB,
    fun t => if ht : t.1 < s₁ then cA ⟨t.1, ht⟩ else 0,
    fun t => if ht : t.1 < s₁ then cB ⟨t.1, ht⟩ else 0, ?_, ?_⟩
  · rw [hA]; congr 1; symm
    rw [← sum_fin_pad hs (fun t => cA t • rankOneMat (u t) (v t))]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.1 < s₁ <;> simp [ht]
  · rw [hB]; congr 1; symm
    rw [← sum_fin_pad hs (fun t => cB t • rankOneMat (u t) (v t))]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.1 < s₁ <;> simp [ht]

private lemma hasDiagPlusExtra_of_equiv {n s : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (P₀ Q₀ : Matrix (Fin n) (Fin n) ℂ) (hP₀ : IsUnit P₀) (hQ₀ : IsUnit Q₀)
    (h : HasDiagPlusExtra (P₀ * A * Q₀) (P₀ * B * Q₀) s) : HasDiagPlusExtra A B s := by
  rcases h with ⟨P, Q, hP, hQ, u, v, dA, dB, cA, cB, hA, hB⟩
  refine ⟨P * P₀, Q₀ * Q, hP.mul hP₀, hQ₀.mul hQ, u, v, dA, dB, cA, cB, ?_, ?_⟩
  · simpa [Matrix.mul_assoc] using hA
  · simpa [Matrix.mul_assoc] using hB

private lemma hasDiagPlusExtra_transpose {n s : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : HasDiagPlusExtra A.transpose B.transpose s) : HasDiagPlusExtra A B s := by
  rcases h with ⟨P, Q, hP, hQ, u, v, dA, dB, cA, cB, hA, hB⟩
  have hPt : IsUnit P.transpose := by
    rw [Matrix.isUnit_iff_isUnit_det] at hP ⊢
    rwa [Matrix.det_transpose]
  have hQt : IsUnit Q.transpose := by
    rw [Matrix.isUnit_iff_isUnit_det] at hQ ⊢
    rwa [Matrix.det_transpose]
  refine ⟨Q.transpose, P.transpose, hQt, hPt, v, u, dA, dB, cA, cB, ?_, ?_⟩
  · have h1 := congr_arg Matrix.transpose hA
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_add,
      Matrix.diagonal_transpose, Matrix.transpose_sum, Matrix.transpose_smul] at h1
    rw [Matrix.mul_assoc, h1]; congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1; ext i j; simp [rankOneMat, mul_comm]
  · have h1 := congr_arg Matrix.transpose hB
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_add,
      Matrix.diagonal_transpose, Matrix.transpose_sum, Matrix.transpose_smul] at h1
    rw [Matrix.mul_assoc, h1]; congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1; ext i j; simp [rankOneMat, mul_comm]

private lemma hasDiagPlusExtra_of_linComb {n s : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (a b c d : ℂ) (hdet : a * d - b * c ≠ 0)
    (h : HasDiagPlusExtra (a • A + b • B) (c • A + d • B) s) : HasDiagPlusExtra A B s := by
  rcases h with ⟨P, Q, hP, hQ, u, v, d1, d2, c1, c2, h1, h2⟩
  let Δ := a * d - b * c
  refine ⟨P, Q, hP, hQ, u, v,
    fun i => Δ⁻¹ * (d * d1 i - b * d2 i),
    fun i => Δ⁻¹ * (-c * d1 i + a * d2 i),
    fun t => Δ⁻¹ * (d * c1 t - b * c2 t),
    fun t => Δ⁻¹ * (-c * c1 t + a * c2 t), ?_, ?_⟩
  · have hlin : P * A * Q =
        Δ⁻¹ • (d • (P * (a • A + b • B) * Q) - b • (P * (c • A + d • B) * Q)) := by
      ext i j
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [Δ, hdet]
      ring
    rw [hlin, h1, h2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.sum_apply, smul_eq_mul]
    have hsum : ∑ x : Fin s, Δ⁻¹ * (d * c1 x - b * c2 x) * rankOneMat (u x) (v x) i j =
        Δ⁻¹ * (d * ∑ x : Fin s, c1 x * rankOneMat (u x) (v x) i j -
               b * ∑ x : Fin s, c2 x * rankOneMat (u x) (v x) i j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsum]
    split_ifs <;> ring
  · have hlin : P * B * Q =
        Δ⁻¹ • (-c • (P * (a • A + b • B) * Q) + a • (P * (c • A + d • B) * Q)) := by
      ext i j
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [Δ, hdet]
      ring
    rw [hlin, h1, h2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.sum_apply, smul_eq_mul]
    have hsum : ∑ x : Fin s, Δ⁻¹ * (-c * c1 x + a * c2 x) * rankOneMat (u x) (v x) i j =
        Δ⁻¹ * (-(c * ∑ x : Fin s, c1 x * rankOneMat (u x) (v x) i j) +
               a * ∑ x : Fin s, c2 x * rankOneMat (u x) (v x) i j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsum]
    split_ifs <;> ring

private lemma hasDiagPlusExtra_of_blockDiag {n₁ n₂ s₁ s₂ : ℕ}
    (A₁ B₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ B₂ : Matrix (Fin n₂) (Fin n₂) ℂ)
    (h1 : HasDiagPlusExtra A₁ B₁ s₁) (h2 : HasDiagPlusExtra A₂ B₂ s₂) :
    HasDiagPlusExtra
      ((Matrix.fromBlocks A₁ 0 0 A₂).reindex finSumFinEquiv finSumFinEquiv)
      ((Matrix.fromBlocks B₁ 0 0 B₂).reindex finSumFinEquiv finSumFinEquiv)
      (s₁ + s₂) := by
  rcases h1 with ⟨P₁, Q₁, hP₁, hQ₁, u₁, v₁, dA₁, dB₁, cA₁, cB₁, hA₁, hB₁⟩
  rcases h2 with ⟨P₂, Q₂, hP₂, hQ₂, u₂, v₂, dA₂, dB₂, cA₂, cB₂, hA₂, hB₂⟩
  let P : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ :=
    (Matrix.fromBlocks P₁ 0 0 P₂).reindex finSumFinEquiv finSumFinEquiv
  let Q : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ :=
    (Matrix.fromBlocks Q₁ 0 0 Q₂).reindex finSumFinEquiv finSumFinEquiv
  have hP : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det] at hP₁ hP₂ ⊢
    simp only [P, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    exact hP₁.mul hP₂
  have hQ : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det] at hQ₁ hQ₂ ⊢
    simp only [Q, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    exact hQ₁.mul hQ₂
  let padL : (Fin n₁ → ℂ) → (Fin (n₁ + n₂) → ℂ) := fun w k =>
    match finSumFinEquiv.symm k with
    | Sum.inl i => w i
    | Sum.inr _ => 0
  let padR : (Fin n₂ → ℂ) → (Fin (n₁ + n₂) → ℂ) := fun w k =>
    match finSumFinEquiv.symm k with
    | Sum.inl _ => 0
    | Sum.inr j => w j
  let u : Fin (s₁ + s₂) → Fin (n₁ + n₂) → ℂ := fun t =>
    match finSumFinEquiv.symm t with
    | Sum.inl t₁ => padL (u₁ t₁)
    | Sum.inr t₂ => padR (u₂ t₂)
  let v : Fin (s₁ + s₂) → Fin (n₁ + n₂) → ℂ := fun t =>
    match finSumFinEquiv.symm t with
    | Sum.inl t₁ => padL (v₁ t₁)
    | Sum.inr t₂ => padR (v₂ t₂)
  let dA : Fin (n₁ + n₂) → ℂ := fun k =>
    match finSumFinEquiv.symm k with
    | Sum.inl i => dA₁ i
    | Sum.inr j => dA₂ j
  let dB : Fin (n₁ + n₂) → ℂ := fun k =>
    match finSumFinEquiv.symm k with
    | Sum.inl i => dB₁ i
    | Sum.inr j => dB₂ j
  let cA : Fin (s₁ + s₂) → ℂ := fun t =>
    match finSumFinEquiv.symm t with
    | Sum.inl t₁ => cA₁ t₁
    | Sum.inr t₂ => cA₂ t₂
  let cB : Fin (s₁ + s₂) → ℂ := fun t =>
    match finSumFinEquiv.symm t with
    | Sum.inl t₁ => cB₁ t₁
    | Sum.inr t₂ => cB₂ t₂
  have hmul : ∀ (X₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (X₂ : Matrix (Fin n₂) (Fin n₂) ℂ),
      P * (Matrix.fromBlocks X₁ 0 0 X₂).reindex finSumFinEquiv finSumFinEquiv * Q =
      (Matrix.fromBlocks (P₁ * X₁ * Q₁) 0 0 (P₂ * X₂ * Q₂)).reindex finSumFinEquiv finSumFinEquiv := by
    intro X₁ X₂
    have hre : ∀ (M N : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ),
        M.reindex finSumFinEquiv finSumFinEquiv * N.reindex finSumFinEquiv finSumFinEquiv =
        (M * N).reindex finSumFinEquiv finSumFinEquiv := by
      intro M N; ext a b
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp finSumFinEquiv]
      simp
    simp only [P, Q, hre, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
  have hsum_split : ∀ (f : Fin (s₁ + s₂) → ℂ),
      (∑ t : Fin (s₁ + s₂), f t) =
      (∑ t₁ : Fin s₁, f (finSumFinEquiv (Sum.inl t₁))) +
      (∑ t₂ : Fin s₂, f (finSumFinEquiv (Sum.inr t₂))) := by
    intro f
    rw [← Equiv.sum_comp finSumFinEquiv f, Fintype.sum_sum_type]
  refine ⟨P, Q, hP, hQ, u, v, dA, dB, cA, cB, ?_, ?_⟩
  · rw [hmul A₁ A₂, hA₁, hA₂]
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat,
      Matrix.of_apply]
    rw [hsum_split]
    cases ha : finSumFinEquiv.symm a with
    | inl i =>
      cases hb : finSumFinEquiv.symm b with
      | inl j =>
        have hab : (a = b) ↔ (i = j) := by
          constructor
          · intro h; subst h; rw [ha] at hb; exact Sum.inl.inj hb
          · intro h; subst h; exact finSumFinEquiv.symm.injective (ha.trans hb.symm)
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          dA, ha, hb, cA, u, v, padL, padR, Equiv.symm_apply_apply, mul_zero,
          Finset.sum_const_zero, add_zero, hab]
      | inr j =>
        have hab : a ≠ b := by intro h; subst h; rw [ha] at hb; cases hb
        simp [Matrix.fromBlocks_apply₁₂, hab, u, v, padL, padR, ha, hb]
    | inr i =>
      cases hb : finSumFinEquiv.symm b with
      | inl j =>
        have hab : a ≠ b := by intro h; subst h; rw [ha] at hb; cases hb
        simp [Matrix.fromBlocks_apply₂₁, hab, u, v, padL, padR, ha, hb]
      | inr j =>
        have hab : (a = b) ↔ (i = j) := by
          constructor
          · intro h; subst h; rw [ha] at hb; exact Sum.inr.inj hb
          · intro h; subst h; exact finSumFinEquiv.symm.injective (ha.trans hb.symm)
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          dA, ha, hb, cA, u, v, padL, padR, Equiv.symm_apply_apply, mul_zero,
          Finset.sum_const_zero, zero_add, hab]
  · rw [hmul B₁ B₂, hB₁, hB₂]
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat,
      Matrix.of_apply]
    rw [hsum_split]
    cases ha : finSumFinEquiv.symm a with
    | inl i =>
      cases hb : finSumFinEquiv.symm b with
      | inl j =>
        have hab : (a = b) ↔ (i = j) := by
          constructor
          · intro h; subst h; rw [ha] at hb; exact Sum.inl.inj hb
          · intro h; subst h; exact finSumFinEquiv.symm.injective (ha.trans hb.symm)
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          dB, ha, hb, cB, u, v, padL, padR, Equiv.symm_apply_apply, mul_zero,
          Finset.sum_const_zero, add_zero, hab]
      | inr j =>
        have hab : a ≠ b := by intro h; subst h; rw [ha] at hb; cases hb
        simp [Matrix.fromBlocks_apply₁₂, hab, u, v, padL, padR, ha, hb]
    | inr i =>
      cases hb : finSumFinEquiv.symm b with
      | inl j =>
        have hab : a ≠ b := by intro h; subst h; rw [ha] at hb; cases hb
        simp [Matrix.fromBlocks_apply₂₁, hab, u, v, padL, padR, ha, hb]
      | inr j =>
        have hab : (a = b) ↔ (i = j) := by
          constructor
          · intro h; subst h; rw [ha] at hb; exact Sum.inr.inj hb
          · intro h; subst h; exact finSumFinEquiv.symm.injective (ha.trans hb.symm)
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          dB, ha, hb, cB, u, v, padL, padR, Equiv.symm_apply_apply, mul_zero,
          Finset.sum_const_zero, zero_add, hab]

private lemma hasDiagPlusExtra_reindex {n₁ n₂ s : ℕ} (e : Fin n₁ ≃ Fin n₂)
    {A B : Matrix (Fin n₁) (Fin n₁) ℂ} (h : HasDiagPlusExtra A B s) :
    HasDiagPlusExtra (A.reindex e e) (B.reindex e e) s := by
  have hn : n₁ = n₂ := by simpa using Fintype.card_eq.mpr ⟨e⟩
  subst hn
  let E : Matrix (Fin n₁) (Fin n₁) ℂ := Matrix.of fun i j => if e j = i then 1 else 0
  let Einv : Matrix (Fin n₁) (Fin n₁) ℂ := Matrix.of fun i j => if e i = j then 1 else 0
  have hEE : E * Einv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, E, Einv, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hk
      have hne : e k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hEE' : Einv * E = 1 := by
    ext i j
    simp only [Matrix.mul_apply, E, Einv, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hre : ∀ X : Matrix (Fin n₁) (Fin n₁) ℂ, Einv * X.reindex e e * E = X := by
    intro X; ext i j
    simp only [Matrix.mul_apply, E, Einv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (e j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (e i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply hasDiagPlusExtra_of_equiv Einv E ⟨⟨Einv, E, hEE', hEE⟩, rfl⟩ ⟨⟨E, Einv, hEE, hEE'⟩, rfl⟩
  rwa [hre A, hre B]

/-- Primitive `k`-th root of unity `exp(2πi / k)` for `k ≥ 1`. -/
private noncomputable def rootOfUnity (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))

private lemma rootOfUnity_pow_eq_one {k : ℕ} (hk : 1 ≤ k) :
    (rootOfUnity k) ^ k = 1 := by
  rw [rootOfUnity, ← Complex.exp_nat_mul]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (k : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hk0]
  rw [h1, Complex.exp_two_pi_mul_I]

private lemma rootOfUnity_pow_ne_one {k r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < k) :
    (rootOfUnity k) ^ r ≠ 1 := by
  intro h1
  rw [rootOfUnity, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨m, hm⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have heq : (r : ℂ) / (k : ℂ) = (m : ℂ) := by
    have hmul : (r : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    have hmul2 : ((r : ℂ) / (k : ℂ) - (m : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
      linear_combination hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul2).resolve_right (mul_ne_zero (mul_ne_zero h2 hpi) hI))
  have heq' : (r : ℂ) = (m : ℂ) * (k : ℂ) := by
    calc (r : ℂ) = (r : ℂ) / (k : ℂ) * (k : ℂ) := by field_simp [hk0]
      _ = (m : ℂ) * (k : ℂ) := by rw [heq]
  have hint : (r : ℤ) = m * (k : ℤ) := by exact_mod_cast heq'
  have hm_pos : 1 ≤ m := by nlinarith
  nlinarith

/-- Geometric sum orthogonality for `rootOfUnity k`: `∑_{j < k} (ζ^r)^j = k` if `k ∣ r`, else `0`. -/
private lemma dft_sum_pow {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∑ j : Fin k, ((rootOfUnity k) ^ r) ^ j.1 =
      if k ∣ r then (k : ℂ) else 0 := by
  by_cases hd : k ∣ r
  · simp only [hd, ↓reduceIte]
    rcases hd with ⟨q, rfl⟩
    have h1 : (rootOfUnity k) ^ (k * q) = 1 := by
      rw [pow_mul, rootOfUnity_pow_eq_one hk, one_pow]
    simp [h1]
  · simp only [hd, ↓reduceIte]
    have hne : (rootOfUnity k) ^ r ≠ 1 := by
      have hmod : (rootOfUnity k) ^ r = (rootOfUnity k) ^ (r % k) := by
        conv_lhs => rw [← Nat.div_add_mod r k, pow_add, pow_mul, rootOfUnity_pow_eq_one hk,
          one_pow, one_mul]
      rw [hmod]
      have hpos : 1 ≤ r % k := by
        have h0 : r % k ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        omega
      exact rootOfUnity_pow_ne_one hpos (Nat.mod_lt r (by omega))
    have hgeom : (∑ j : Fin k, ((rootOfUnity k) ^ r) ^ j.1) * ((rootOfUnity k) ^ r - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ((rootOfUnity k) ^ r) ^ j) k,
        geom_sum_mul, ← pow_mul, mul_comm r k, pow_mul, rootOfUnity_pow_eq_one hk, one_pow,
        sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

/-- The `k × k` DFT matrix `W_{r, j} = ζ^(r * j)` is invertible with explicit inverse. -/
private lemma dft_matrix_isUnit {k : ℕ} (hk : 1 ≤ k) :
    let W : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r j => (rootOfUnity k) ^ (r.1 * j.1)
    let Winv : Matrix (Fin k) (Fin k) ℂ :=
      Matrix.of fun j r => (k : ℂ)⁻¹ * (rootOfUnity k) ^ (r.1 * (k - j.1))
    Winv * W = 1 ∧ IsUnit W ∧ IsUnit Winv := by
  intro W Winv
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : Winv * W = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Winv, W, Matrix.of_apply, Matrix.one_apply]
    have hsum : ∑ r : Fin k, (k : ℂ)⁻¹ * (rootOfUnity k) ^ (r.1 * (k - j₁.1)) *
        (rootOfUnity k) ^ (r.1 * j₂.1) =
        (k : ℂ)⁻¹ * ∑ r : Fin k, ((rootOfUnity k) ^ (k - j₁.1 + j₂.1)) ^ r.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc, ← pow_add, ← pow_mul]
      congr 2; ring
    rw [hsum, dft_sum_pow hk (k - j₁.1 + j₂.1)]
    by_cases hjj : j₁ = j₂
    · subst hjj
      have hd : k ∣ k - j₁.1 + j₁.1 := by
        rw [Nat.sub_add_cancel (le_of_lt j₁.2)]
      simp [inv_mul_cancel₀ hk0]
    · have hnd : ¬ k ∣ k - j₁.1 + j₂.1 := by
        intro ⟨q, hq⟩
        have hlt1 : 0 < k - j₁.1 + j₂.1 := by omega
        have hlt2 : k - j₁.1 + j₂.1 < 2 * k := by omega
        have hq1 : q = 1 := by nlinarith
        subst hq1
        exact hjj (Fin.ext (by omega))
      simp [hnd, hjj]
  have hdet_mul : Winv.det * W.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hW_u : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr
    (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet_mul))
  have hWinv_u : IsUnit Winv := (Matrix.isUnit_iff_isUnit_det Winv).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet_mul))
  exact ⟨hmul, hW_u, hWinv_u⟩

/-- Upper Jordan block `J_k(lam)` with `lam` on the diagonal and `1` on the superdiagonal. -/
private def jordanBlock (k : ℕ) (lam : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => if i = j then lam else if i.1 + 1 = j.1 then 1 else 0

/-- For `k ≥ 2`, `(1, J_k(lam))` satisfies `HasDiagPlusExtra _ _ 1` (since `J_k(lam) + E_{k-1,0}`
is diagonalized by the DFT matrix). -/
private lemma hasDiagPlusExtra_one_jordan {k : ℕ} (hk : 2 ≤ k) (lam : ℂ) :
    HasDiagPlusExtra (1 : Matrix (Fin k) (Fin k) ℂ) (jordanBlock k lam) 1 := by
  have hk1 : 1 ≤ k := by omega
  let W : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r j => (rootOfUnity k) ^ (r.1 * j.1)
  let Winv : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.of fun j r => (k : ℂ)⁻¹ * (rootOfUnity k) ^ (r.1 * (k - j.1))
  obtain ⟨hWinvW, hWu, hWinvu⟩ := dft_matrix_isUnit hk1
  let eLast : Fin k := ⟨k - 1, by omega⟩
  let eFirst : Fin k := ⟨0, by omega⟩
  let M : Matrix (Fin k) (Fin k) ℂ :=
    jordanBlock k lam + rankOneMat (Pi.single eLast 1) (Pi.single eFirst 1)
  have hMW : M * W = W * Matrix.diagonal (fun j : Fin k => lam + (rootOfUnity k) ^ j.1) := by
    ext r j
    simp only [Matrix.mul_apply, M, Matrix.add_apply, jordanBlock, rankOneMat, Matrix.of_apply,
      W, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hr : r.1 + 1 < k
    · let r' : Fin k := ⟨r.1 + 1, hr⟩
      have hne_last : r ≠ eLast := fun h => by
        have := congr_arg Fin.val h; simp [eLast] at this; omega
      have hsplit : ∀ x : Fin k,
          ((if r = x then lam else if r.1 + 1 = x.1 then 1 else 0) +
            (Pi.single eLast (1 : ℂ) : Fin k → ℂ) r * (Pi.single eFirst (1 : ℂ) : Fin k → ℂ) x) *
            (rootOfUnity k) ^ (x.1 * j.1) =
          (if x = r then lam * (rootOfUnity k) ^ (r.1 * j.1) else 0) +
          (if x = r' then (rootOfUnity k) ^ (r'.1 * j.1) else 0) := by
        intro x
        rw [Pi.single_eq_of_ne hne_last, zero_mul, add_zero]
        by_cases hxr : x = r
        · subst hxr
          have hne' : x ≠ r' := fun h => by
            have := congr_arg Fin.val h; simp [r'] at this
          simp [hne']
        · have hrx : r ≠ x := Ne.symm hxr
          by_cases hxr' : x = r'
          · subst hxr'
            simp [hrx, hxr, r']
          · have hneq : r.1 + 1 ≠ x.1 := fun h => hxr' (Fin.ext h.symm)
            simp [hrx, hxr, hxr', hneq]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, r']
      rw [add_mul, one_mul, pow_add, mul_add]
      ring
    · have hreq : r = eLast := Fin.ext (by simp [eLast]; omega)
      subst hreq
      have hsplit : ∀ x : Fin k,
          ((if eLast = x then lam else if eLast.1 + 1 = x.1 then 1 else 0) +
            (Pi.single eLast (1 : ℂ) : Fin k → ℂ) eLast * (Pi.single eFirst (1 : ℂ) : Fin k → ℂ) x) *
            (rootOfUnity k) ^ (x.1 * j.1) =
          (if x = eLast then lam * (rootOfUnity k) ^ (eLast.1 * j.1) else 0) +
          (if x = eFirst then 1 else 0) := by
        intro x
        have hne_succ : eLast.1 + 1 ≠ x.1 := by simp [eLast]; omega
        rw [Pi.single_eq_same, one_mul]
        by_cases hxl : x = eLast
        · subst hxl
          have hne0 : eLast ≠ eFirst := fun h => by
            have := congr_arg Fin.val h; simp [eLast, eFirst] at this; omega
          simp [hne0]
        · have hlx : eLast ≠ x := Ne.symm hxl
          by_cases hx0 : x = eFirst
          · subst hx0
            simp [hlx, hxl, eFirst]
          · simp [hlx, hxl, hx0, hne_succ]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hpow : (rootOfUnity k) ^ (eLast.1 * j.1) * (rootOfUnity k) ^ j.1 = 1 := by
        rw [← pow_add, show eLast.1 * j.1 + j.1 = k * j.1 by
          simp [eLast]; zify [hk1]; ring, pow_mul, rootOfUnity_pow_eq_one hk1, one_pow]
      linear_combination -hpow
  have hWinvMW : Winv * M * W =
      Matrix.diagonal (fun j : Fin k => lam + (rootOfUnity k) ^ j.1) := by
    rw [Matrix.mul_assoc, hMW, ← Matrix.mul_assoc, hWinvW, Matrix.one_mul]
  refine ⟨Winv, W, hWinvu, hWu,
    fun _ => Winv.mulVec (Pi.single eLast 1),
    fun _ => W.transpose.mulVec (Pi.single eFirst 1),
    fun _ => 1, fun j => lam + (rootOfUnity k) ^ j.1, fun _ => 0, fun _ => -1, ?_, ?_⟩
  · simp only [Matrix.mul_one, Matrix.diagonal_one, zero_smul, Finset.sum_const_zero, add_zero]
    exact hWinvW
  · have hJ : jordanBlock k lam = M - rankOneMat (Pi.single eLast 1) (Pi.single eFirst 1) := by
      simp [M]
    rw [hJ, Matrix.mul_sub, Matrix.sub_mul, hWinvMW, mul_rankOneMat_mul]
    simp [sub_eq_add_neg]

/-- Conjugating a `(1, M)` pair by an `M`-invariant direct sum `V = W ⊕ U` splits it into
block-diagonal form `(1, M_W) ⊕ (1, M_U)`. -/
private lemma hasDiagPlusExtra_of_invariant_compl {n s₁ s₂ : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (W U : Submodule ℂ (Fin n → ℂ))
    (hcompl : IsCompl W U)
    (hW_inv : ∀ x ∈ W, M.mulVec x ∈ W) (hU_inv : ∀ x ∈ U, M.mulVec x ∈ U)
    (hW_bound : ∀ (n₁ : ℕ) (bW : Module.Basis (Fin n₁) ℂ W),
      HasDiagPlusExtra (1 : Matrix (Fin n₁) (Fin n₁) ℂ)
        (LinearMap.toMatrix bW bW (M.toLin'.restrict hW_inv)) s₁)
    (hU_bound : ∀ (n₂ : ℕ) (bU : Module.Basis (Fin n₂) ℂ U),
      HasDiagPlusExtra (1 : Matrix (Fin n₂) (Fin n₂) ℂ)
        (LinearMap.toMatrix bU bU (M.toLin'.restrict hU_inv)) s₂) :
    HasDiagPlusExtra (1 : Matrix (Fin n) (Fin n) ℂ) M (s₁ + s₂) := by
  let n₁ := Module.finrank ℂ W
  let n₂ := Module.finrank ℂ U
  have hdim : n₁ + n₂ = n := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    simpa [n₁, n₂] using h1
  let bW : Module.Basis (Fin n₁) ℂ W := Module.finBasis ℂ W
  let bU : Module.Basis (Fin n₂) ℂ U := Module.finBasis ℂ U
  let M₁ : Matrix (Fin n₁) (Fin n₁) ℂ := LinearMap.toMatrix bW bW (M.toLin'.restrict hW_inv)
  let M₂ : Matrix (Fin n₂) (Fin n₂) ℂ := LinearMap.toMatrix bU bU (M.toLin'.restrict hU_inv)
  let e : Fin (n₁ + n₂) ≃ Fin n := finCongr hdim
  -- Build the change-of-basis matrix Q whose columns are the basis vectors of W and U.
  let colVec : Fin (n₁ + n₂) → Fin n → ℂ := fun k =>
    match finSumFinEquiv.symm k with
    | Sum.inl i => (bW i).1
    | Sum.inr j => (bU j).1
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c => colVec (e.symm c) r
  have hcol_li : LinearIndependent ℂ (fun c : Fin n => colVec (e.symm c)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hsplit : ∑ i : Fin n₁, f (e (finSumFinEquiv (Sum.inl i))) • (bW i).1 +
        ∑ j : Fin n₂, f (e (finSumFinEquiv (Sum.inr j))) • (bU j).1 = 0 := by
      have h1 : ∑ c : Fin n, f c • colVec (e.symm c) =
          ∑ k : Fin (n₁ + n₂), f (e k) • colVec k := by
        rw [← Equiv.sum_comp e]
        simp
      rw [h1, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] at hf
      simpa [colVec] using hf
    have hWmem : (∑ i : Fin n₁, f (e (finSumFinEquiv (Sum.inl i))) • (bW i).1) ∈ W :=
      Submodule.sum_mem W fun i _ => W.smul_mem _ (bW i).2
    have hUmem : (∑ j : Fin n₂, f (e (finSumFinEquiv (Sum.inr j))) • (bU j).1) ∈ U :=
      Submodule.sum_mem U fun j _ => U.smul_mem _ (bU j).2
    have hW0 : ∑ i : Fin n₁, f (e (finSumFinEquiv (Sum.inl i))) • (bW i).1 = 0 := by
      have hmemU : (∑ i : Fin n₁, f (e (finSumFinEquiv (Sum.inl i))) • (bW i).1) ∈ U := by
        have : ∑ i : Fin n₁, f (e (finSumFinEquiv (Sum.inl i))) • (bW i).1 =
            -(∑ j : Fin n₂, f (e (finSumFinEquiv (Sum.inr j))) • (bU j).1) :=
          eq_neg_of_add_eq_zero_left hsplit
        rw [this]; exact U.neg_mem hUmem
      have hinf : (∑ i : Fin n₁, f (e (finSumFinEquiv (Sum.inl i))) • (bW i).1) ∈ W ⊓ U :=
        ⟨hWmem, hmemU⟩
      rw [hcompl.inf_eq_bot] at hinf
      exact (Submodule.mem_bot ℂ).mp hinf
    have hU0 : ∑ j : Fin n₂, f (e (finSumFinEquiv (Sum.inr j))) • (bU j).1 = 0 := by
      rw [hW0, zero_add] at hsplit; exact hsplit
    have hW0' : ∑ i : Fin n₁, f (e (finSumFinEquiv (Sum.inl i))) • bW i = 0 := by
      apply Subtype.ext; simpa using hW0
    have hU0' : ∑ j : Fin n₂, f (e (finSumFinEquiv (Sum.inr j))) • bU j = 0 := by
      apply Subtype.ext; simpa using hU0
    have hfW := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hW0'
    have hfU := Fintype.linearIndependent_iff.mp bU.linearIndependent _ hU0'
    intro c
    cases hk : finSumFinEquiv.symm (e.symm c) with
    | inl i =>
      have hc : c = e (finSumFinEquiv (Sum.inl i)) := by
        rw [← hk]; simp
      rw [hc]; exact hfW i
    | inr j =>
      have hc : c = e (finSumFinEquiv (Sum.inr j)) := by
        rw [← hk]; simp
      rw [hc]; exact hfU j
  have hQ_det : Q.det ≠ 0 := by
    intro h0
    obtain ⟨f, hf0, hQf⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ c : Fin n, f c • colVec (e.symm c) = 0 := by
      ext r
      have hr := congr_fun hQf r
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, Pi.zero_apply] at hr
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      convert hr using 2 with c; ring
    have hall := Fintype.linearIndependent_iff.mp hcol_li f hsum
    exact hf0 (funext hall)
  have hQ_unit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hQ_det)
  have hQinv_unit : IsUnit Q⁻¹ := (Matrix.isUnit_iff_isUnit_det Q⁻¹).mpr (by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hQ_det))
  let Bblock : Matrix (Fin n) (Fin n) ℂ :=
    ((Matrix.fromBlocks M₁ 0 0 M₂).reindex finSumFinEquiv finSumFinEquiv).reindex e e
  have hMQ : M * Q = Q * Bblock := by
    ext r c
    have hMQ_col : (M * Q) r c = M.mulVec (colVec (e.symm c)) r := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
    rw [hMQ_col]
    cases hc : finSumFinEquiv.symm (e.symm c) with
    | inl i =>
      have hres : M.toLin'.restrict hW_inv (bW i) = ∑ i' : Fin n₁, M₁ i' i • bW i' := by
        rw [← bW.sum_repr (M.toLin'.restrict hW_inv (bW i))]
        refine Finset.sum_congr rfl fun i' _ => ?_
        have hM1 : M₁ i' i = bW.repr (M.toLin'.restrict hW_inv (bW i)) i' :=
          LinearMap.toMatrix_apply bW bW (M.toLin'.restrict hW_inv) i' i
        rw [hM1]
      have hval : (M.mulVec (bW i).1) r = ∑ i' : Fin n₁, M₁ i' i * (bW i').1 r := by
        have h1 := congr_fun (congr_arg Subtype.val hres) r
        change (M.mulVec (bW i).1) r = (∑ i' : Fin n₁, M₁ i' i • bW i').1 r at h1
        simpa [Submodule.coe_sum] using h1
      simp only [colVec, hc, Matrix.mul_apply, Q, Bblock, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.of_apply]
      rw [hval, ← Equiv.sum_comp e, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun i' _ => by ring
    | inr j =>
      have hres : M.toLin'.restrict hU_inv (bU j) = ∑ j' : Fin n₂, M₂ j' j • bU j' := by
        rw [← bU.sum_repr (M.toLin'.restrict hU_inv (bU j))]
        refine Finset.sum_congr rfl fun j' _ => ?_
        have hM2 : M₂ j' j = bU.repr (M.toLin'.restrict hU_inv (bU j)) j' :=
          LinearMap.toMatrix_apply bU bU (M.toLin'.restrict hU_inv) j' j
        rw [hM2]
      have hval : (M.mulVec (bU j).1) r = ∑ j' : Fin n₂, M₂ j' j * (bU j').1 r := by
        have h1 := congr_fun (congr_arg Subtype.val hres) r
        change (M.mulVec (bU j).1) r = (∑ j' : Fin n₂, M₂ j' j • bU j').1 r at h1
        simpa [Submodule.coe_sum] using h1
      simp only [colVec, hc, Matrix.mul_apply, Q, Bblock, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.of_apply]
      rw [hval, ← Equiv.sum_comp e, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun j' _ => by ring
  have hQinvMQ : Q⁻¹ * M * Q = Bblock := by
    rw [Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ_det), Matrix.one_mul]
  have hQinv1Q : Q⁻¹ * (1 : Matrix (Fin n) (Fin n) ℂ) * Q =
      ((Matrix.fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) ℂ) 0 0
        (1 : Matrix (Fin n₂) (Fin n₂) ℂ)).reindex finSumFinEquiv finSumFinEquiv).reindex e e := by
    rw [Matrix.mul_one, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ_det)]
    ext a b
    simp only [Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases ha : finSumFinEquiv.symm (e.symm a) with
    | inl i =>
      cases hb : finSumFinEquiv.symm (e.symm b) with
      | inl j =>
        have hab : (a = b) ↔ (i = j) := by
          constructor
          · intro h; subst h; rw [ha] at hb; exact Sum.inl.inj hb
          · intro h; subst h; exact e.symm.injective (finSumFinEquiv.symm.injective (ha.trans hb.symm))
        simp [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hab]
      | inr j =>
        have hab : a ≠ b := by intro h; subst h; rw [ha] at hb; cases hb
        simp [Matrix.fromBlocks_apply₁₂, hab]
    | inr i =>
      cases hb : finSumFinEquiv.symm (e.symm b) with
      | inl j =>
        have hab : a ≠ b := by intro h; subst h; rw [ha] at hb; cases hb
        simp [Matrix.fromBlocks_apply₂₁, hab]
      | inr j =>
        have hab : (a = b) ↔ (i = j) := by
          constructor
          · intro h; subst h; rw [ha] at hb; exact Sum.inr.inj hb
          · intro h; subst h; exact e.symm.injective (finSumFinEquiv.symm.injective (ha.trans hb.symm))
        simp [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hab]
  apply hasDiagPlusExtra_of_equiv Q⁻¹ Q hQinv_unit hQ_unit
  rw [hQinv1Q, hQinvMQ]
  exact hasDiagPlusExtra_reindex e
    (hasDiagPlusExtra_of_blockDiag (1 : Matrix (Fin n₁) (Fin n₁) ℂ) M₁
      (1 : Matrix (Fin n₂) (Fin n₂) ℂ) M₂ (hW_bound n₁ bW) (hU_bound n₂ bU))

/-- Every regular pair `(1, M)` of `n × n` complex matrices satisfies `HasDiagPlusExtra 1 M (n / 2)`. -/
private lemma hasDiagPlusExtra_one_mat :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
      HasDiagPlusExtra (1 : Matrix (Fin n) (Fin n) ℂ) M (n / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M
    by_cases hn : n ≤ 1
    · refine hasDiagPlusExtra_mono (Nat.zero_le _) ?_
      refine ⟨1, 1, isUnit_one, isUnit_one, 0, 0, fun _ => 1, fun i => M i i, 0, 0, ?_, ?_⟩
      · simp [Matrix.diagonal_one]
      · ext i j
        have hij : i = j := Fin.ext (by omega)
        subst hij
        simp
    push Not at hn
    -- Pick an eigenvalue lam of M using algebraic closure of ℂ.
    have hcp_deg : M.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree M.charpoly_monic.ne_zero]
      have h1 : M.charpoly.natDegree = n := by simp [M.charpoly_natDegree_eq_dim]
      rw [h1]
      exact_mod_cast (show n ≠ 0 by omega)
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root M.charpoly hcp_deg
    let N : Matrix (Fin n) (Fin n) ℂ := M - lam • 1
    -- Fitting decomposition: K = ker (N^n) and R = range (N^n).
    let f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := N.toLin'
    let K : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (f ^ n)
    let R : Submodule ℂ (Fin n → ℂ) := LinearMap.range (f ^ n)
    have hker_stab : ∀ m ≥ n, LinearMap.ker (f ^ m) = K := by
      -- Chain of kernels ker (f^0) ≤ ker (f^1) ≤ ... ≤ ker (f^n) has length n+1 in dim n,
      -- so some step j < n has ker (f^j) = ker (f^(j+1)), hence all subsequent kernels equal.
      have hex_stab : ∃ j ≤ n, LinearMap.ker (f ^ j) = LinearMap.ker (f ^ (j + 1)) := by
        by_contra hno
        push Not at hno
        have hstrict : ∀ j ≤ n, j ≤ Module.finrank ℂ (LinearMap.ker (f ^ j)) := by
          intro j hj
          induction j with
          | zero => exact Nat.zero_le _
          | succ j ihj =>
            have hle : LinearMap.ker (f ^ j) ≤ LinearMap.ker (f ^ (j + 1)) := by
              intro x hx
              simp only [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp] at hx ⊢
              rw [hx, map_zero]
            have hlt : LinearMap.ker (f ^ j) < LinearMap.ker (f ^ (j + 1)) :=
              lt_of_le_of_ne hle (hno j (by omega))
            have hfl := Submodule.finrank_lt_finrank_of_lt hlt
            have := ihj (by omega)
            omega
        have hn1 := hstrict n (le_refl n)
        have hle_n : LinearMap.ker (f ^ n) < LinearMap.ker (f ^ (n + 1)) := by
          refine lt_of_le_of_ne ?_ (hno n (le_refl n))
          intro x hx
          simp only [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp] at hx ⊢
          rw [hx, map_zero]
        have hfl := Submodule.finrank_lt_finrank_of_lt hle_n
        have htop : Module.finrank ℂ (LinearMap.ker (f ^ (n + 1))) ≤ n := by
          simpa using Submodule.finrank_le (LinearMap.ker (f ^ (n + 1)))
        omega
      rcases hex_stab with ⟨j, hj, hstab⟩
      have hall : ∀ d : ℕ, LinearMap.ker (f ^ (j + d)) = LinearMap.ker (f ^ j) := by
        intro d
        induction d with
        | zero => rfl
        | succ d ihd =>
          apply le_antisymm
          · intro x hx
            have hx1 : f x ∈ LinearMap.ker (f ^ (j + d)) := by
              simp only [LinearMap.mem_ker] at hx ⊢
              rwa [← mul_apply_eq_comp, ← pow_succ, Nat.add_assoc]
            rw [ihd] at hx1
            have hx2 : x ∈ LinearMap.ker (f ^ (j + 1)) := by
              simp only [LinearMap.mem_ker] at hx1 ⊢
              rwa [pow_succ, mul_apply_eq_comp]
            rwa [← hstab] at hx2
          · intro x hx
            have hx1 : x ∈ LinearMap.ker (f ^ (j + d)) := by rwa [ihd]
            simp only [LinearMap.mem_ker] at hx1 ⊢
            rw [← Nat.add_assoc, pow_succ', mul_apply_eq_comp, hx1, map_zero]
      intro m hm
      have h1 := hall (m - j)
      have h2 := hall (n - j)
      rw [Nat.add_sub_cancel' (by omega)] at h1 h2
      exact h1.trans h2.symm
    have hKR_compl : IsCompl K R := by
      have hinf : K ⊓ R = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hxK, y, rfl⟩
        have hy : y ∈ LinearMap.ker (f ^ (n + n)) := by
          simp only [LinearMap.mem_ker, pow_add, mul_apply_eq_comp]
          exact hxK
        rw [hker_stab (n + n) (by omega)] at hy
        exact (Submodule.mem_bot ℂ).mpr hy
      have hdim : Module.finrank ℂ K + Module.finrank ℂ R = n := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (f ^ n)
        rw [Module.finrank_fin_fun] at h1
        change Module.finrank ℂ R + Module.finrank ℂ K = n at h1
        omega
      have hsup : K ⊔ R = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq K R
        rw [hinf, finrank_bot, add_zero, hdim] at h1
        rw [Module.finrank_fin_fun]
        exact h1
      exact ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
    have hK_inv : ∀ x ∈ K, M.mulVec x ∈ K := by
      intro x hx
      have hcomm : (f ^ n) (f x) = f ((f ^ n) x) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']
      have hMx : M.mulVec x = f x + lam • x := by
        simp [f, N]
      rw [hMx]
      simp only [K, LinearMap.mem_ker] at hx ⊢
      rw [map_add, map_smul, hcomm, hx, map_zero, smul_zero, add_zero]
    have hR_inv : ∀ x ∈ R, M.mulVec x ∈ R := by
      rintro _ ⟨y, rfl⟩
      have hcomm : f ((f ^ n) y) = (f ^ n) (f y) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', ← pow_succ]
      have hMy : M.mulVec ((f ^ n) y) = (f ^ n) (f y + lam • y) := by
        rw [map_add, map_smul, ← hcomm]
        simp [f, N]
      exact ⟨f y + lam • y, hMy.symm⟩
    -- Check whether 0 < finrank K < n.
    have hK_pos : 0 < Module.finrank ℂ K := by
      have hdet : N.det = 0 := by
        have h1 : (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0 := by
          rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hlam
          simpa [Matrix.smul_one_eq_diagonal] using hlam
        have hN : N = -(lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by simp [N]
        rw [hN, Matrix.det_neg, h1, mul_zero]
      obtain ⟨v, hv0, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hvK : v ∈ K := by
        simp only [K, LinearMap.mem_ker]
        have hstep : (f ^ ((n - 1) + 1)) v = 0 := by
          rw [pow_succ, mul_apply_eq_comp]
          have hfv : f v = 0 := hNv
          rw [hfv, map_zero]
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hstep
      by_contra h0
      have hKbot : K = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      rw [hKbot] at hvK
      exact hv0 ((Submodule.mem_bot ℂ).mp hvK)
    by_cases hK_lt : Module.finrank ℂ K < n
    · have hR_lt : Module.finrank ℂ R < n := by
        have h1 := Submodule.finrank_add_eq_of_isCompl hKR_compl
        simp only [Module.finrank_fin_fun] at h1
        omega
      have hsum_le : Module.finrank ℂ K / 2 + Module.finrank ℂ R / 2 ≤ n / 2 := by
        have h1 := Submodule.finrank_add_eq_of_isCompl hKR_compl
        simp only [Module.finrank_fin_fun] at h1
        omega
      refine hasDiagPlusExtra_mono hsum_le ?_
      refine hasDiagPlusExtra_of_invariant_compl M K R hKR_compl hK_inv hR_inv ?_ ?_
      · intro n₁ bW
        have hn₁ : n₁ = Module.finrank ℂ K := by
          have := Module.finrank_eq_card_basis bW
          simpa using this.symm
        subst hn₁
        exact ih _ hK_lt _
      · intro n₂ bU
        have hn₂ : n₂ = Module.finrank ℂ R := by
          have := Module.finrank_eq_card_basis bU
          simpa using this.symm
        subst hn₂
        exact ih _ hR_lt _
    · -- Otherwise finrank K = n, so K = ⊤, i.e., f^n = 0 (N is nilpotent).
      have hK_top : K = ⊤ := Submodule.eq_top_of_finrank_eq (by
        have hle : Module.finrank ℂ K ≤ n := by simpa using Submodule.finrank_le K
        simp only [Module.finrank_fin_fun]; omega)
      have hfn0 : f ^ n = 0 := by
        apply LinearMap.ext
        intro x
        have hx : x ∈ K := by rw [hK_top]; trivial
        exact hx
      by_cases hf0 : f = 0
      · -- M = lam • 1 is already diagonal!
        have hM_eq : M = Matrix.diagonal (fun _ => lam) := by
          ext i j
          have h1 := congr_fun (LinearMap.ext_iff.mp hf0 (Pi.single j 1)) i
          simp only [f, N, Matrix.toLin'_apply, Matrix.mulVec_single, LinearMap.zero_apply,
            Pi.zero_apply, Pi.smul_apply, Matrix.col_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
            mul_one] at h1
          have h2 : M i j = lam * (if i = j then 1 else 0) := sub_eq_zero.mp h1
          rw [h2, Matrix.diagonal_apply]
          split_ifs <;> simp
        refine hasDiagPlusExtra_mono (Nat.zero_le _) ?_
        refine ⟨1, 1, isUnit_one, isUnit_one, 0, 0, fun _ => 1, fun _ => lam, 0, 0, ?_, ?_⟩
        · simp [Matrix.diagonal_one]
        · simp [hM_eq]
      · -- Let k ≥ 2 be minimal with f^k = 0.
        have hex_k : ∃ m : ℕ, f ^ m = 0 := ⟨n, hfn0⟩
        let k := @Nat.find (fun m : ℕ => f ^ m = 0) (Classical.decPred _) hex_k
        have hfk0 : f ^ k = 0 := @Nat.find_spec (fun m : ℕ => f ^ m = 0) (Classical.decPred _) hex_k
        have hk_le : k ≤ n := @Nat.find_min' (fun m : ℕ => f ^ m = 0) (Classical.decPred _) hex_k n hfn0
        have hk2 : 2 ≤ k := by
          by_contra hlt
          interval_cases hk' : k
          · simp at hfk0
            have h1 := congr_fun (LinearMap.ext_iff.mp hfk0 (Pi.single ⟨0, by omega⟩ 1)) ⟨0, by omega⟩
            simp at h1
          · simp at hfk0
            exact hf0 hfk0
        have hfkm1 : f ^ (k - 1) ≠ 0 :=
          @Nat.find_min (fun m : ℕ => f ^ m = 0) (Classical.decPred _) hex_k (k - 1) (by omega)
        obtain ⟨v, hv⟩ : ∃ v : Fin n → ℂ, (f ^ (k - 1)) v ≠ 0 := by
          by_contra hall; push Not at hall
          exact hfkm1 (LinearMap.ext hall)
        -- Pick a linear functional φ : (Fin n → ℂ) →ₗ[ℂ] ℂ with φ ((f ^ (k - 1)) v) = 1.
        obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → ℂ) →ₗ[ℂ] ℂ, φ ((f ^ (k - 1)) v) = 1 := by
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, (f ^ (k - 1)) v i₀ ≠ 0 := by
            by_contra hall; push Not at hall
            exact hv (funext hall)
          refine ⟨(((f ^ (k - 1)) v i₀)⁻¹ • LinearMap.proj i₀), ?_⟩
          simp [inv_mul_cancel₀ hi₀]
        -- Define cyclic subspace W and invariant complement U.
        let bvec : Fin k → Fin n → ℂ := fun j => (f ^ (k - 1 - j.1)) v
        let W : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (Set.range bvec)
        let U : Submodule ℂ (Fin n → ℂ) := ⨅ j : Fin k, LinearMap.ker (φ.comp (f ^ j.1))
        have hW_inv : ∀ x ∈ W, M.mulVec x ∈ W := by
          intro x hx
          have hfx : f x ∈ W := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
            · rintro _ ⟨j, rfl⟩
              by_cases hj : j.1 = 0
              · have h0 : f (bvec j) = 0 := by
                  simp only [bvec, hj, Nat.sub_zero]
                  rw [← mul_apply_eq_comp, ← pow_succ', show k - 1 + 1 = k by omega, hfk0]
                  rfl
                rw [h0]; exact W.zero_mem
              · have hprev : f (bvec j) = bvec ⟨j.1 - 1, by omega⟩ := by
                  simp only [bvec]
                  rw [← mul_apply_eq_comp, ← pow_succ']
                  congr 2; omega
                rw [hprev]; exact Submodule.subset_span ⟨⟨j.1 - 1, by omega⟩, rfl⟩
            · simp [W.zero_mem]
            · intro a b _ _ ha hb; rw [map_add]; exact W.add_mem ha hb
            · intro c a _ ha; rw [map_smul]; exact W.smul_mem c ha
          have hMx : M.mulVec x = f x + lam • x := by simp [f, N]
          rw [hMx]; exact W.add_mem hfx (W.smul_mem lam hx)
        have hU_inv : ∀ x ∈ U, M.mulVec x ∈ U := by
          intro x hx
          have hfx : f x ∈ U := by
            rw [Submodule.mem_iInf] at hx ⊢
            intro j
            simp only [LinearMap.mem_ker, LinearMap.comp_apply]
            by_cases hj : j.1 + 1 < k
            · have h1 := hx ⟨j.1 + 1, hj⟩
              simp only [LinearMap.mem_ker, LinearMap.comp_apply] at h1
              rwa [← mul_apply_eq_comp, ← pow_succ]
            · have hge : k ≤ j.1 + 1 := by omega
              have h0 : (f ^ j.1) (f x) = 0 := by
                rw [← mul_apply_eq_comp, ← pow_succ, show j.1 + 1 = k + (j.1 + 1 - k) by omega,
                  pow_add, hfk0, zero_mul]
                rfl
              rw [h0, map_zero]
          have hMx : M.mulVec x = f x + lam • x := by simp [f, N]
          rw [hMx]; exact U.add_mem hfx (U.smul_mem lam hx)
        -- Key lemma: if ∑ c_j • bvec j ∈ U, then all c_j = 0!
        have hWU_kill : ∀ (c : Fin k → ℂ), (∑ j : Fin k, c j • bvec j) ∈ U → ∀ j : Fin k, c j = 0 := by
          intro c hc
          have hdesc : ∀ d : ℕ, (hd : d < k) → c ⟨k - 1 - d, by omega⟩ = 0 := by
            intro d
            induction d using Nat.strong_induction_on with
            | ind d ihd =>
              intro hd
              have hmem : (∑ j : Fin k, c j • bvec j) ∈ LinearMap.ker (φ.comp (f ^ (k - 1 - d))) := by
                have := (Submodule.mem_iInf _).mp hc ⟨k - 1 - d, by omega⟩
                exact this
              simp only [LinearMap.mem_ker, LinearMap.comp_apply, map_sum, map_smul] at hmem
              have hterm : ∀ j : Fin k, j ≠ ⟨k - 1 - d, by omega⟩ →
                  c j • φ ((f ^ (k - 1 - d)) (bvec j)) = 0 := by
                intro j hj
                by_cases hgt : k - 1 - d < j.1
                · have hd' : k - 1 - j.1 < d := by omega
                  have hcj : c j = 0 := by
                    have := ihd (k - 1 - j.1) hd' (by omega)
                    convert this using 2
                    ext; dsimp; omega
                  rw [hcj, zero_smul]
                · have hlt : j.1 < k - 1 - d := by
                    have hne : j.1 ≠ k - 1 - d := fun h => hj (Fin.ext h)
                    omega
                  have hpow : (f ^ (k - 1 - d)) (bvec j) = 0 := by
                    simp only [bvec]
                    rw [← mul_apply_eq_comp, ← pow_add,
                      show (k - 1 - d) + (k - 1 - j.1) = k + ((k - 1 - d) + (k - 1 - j.1) - k) by omega,
                      pow_add, hfk0, zero_mul]
                    rfl
                  rw [hpow, map_zero, smul_zero]
              rw [Finset.sum_eq_single ⟨k - 1 - d, by omega⟩
                (fun j _ hj => hterm j hj)
                (fun h => absurd (Finset.mem_univ _) h)] at hmem
              have hdiag : (f ^ (k - 1 - d)) (bvec ⟨k - 1 - d, by omega⟩) = (f ^ (k - 1)) v := by
                simp only [bvec]
                rw [← mul_apply_eq_comp, ← pow_add]
                congr 2; omega
              rw [hdiag, hφ, smul_eq_mul, mul_one] at hmem
              exact hmem
          intro j
          have := hdesc (k - 1 - j.1) (by omega)
          convert this using 2
          ext; dsimp; omega
        have hbvec_li : LinearIndependent ℂ bvec := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          exact hWU_kill c (by rw [hc]; exact U.zero_mem)
        let bW0 : Module.Basis (Fin k) ℂ W :=
          Module.Basis.span hbvec_li
        have hbW0_val : ∀ j : Fin k, (bW0 j).1 = bvec j := fun j =>
          congr_arg Subtype.val (Module.Basis.span_apply hbvec_li j)
        have hW_dim : Module.finrank ℂ W = k := by
          have := Module.finrank_eq_card_basis bW0
          simpa using this
        have hWU_inf : W ⊓ U = ⊥ := by
          rw [eq_bot_iff]
          rintro x ⟨hxW, hxU⟩
          have hrepr : x = ∑ j : Fin k, bW0.repr ⟨x, hxW⟩ j • bvec j := by
            have h1 := bW0.sum_repr ⟨x, hxW⟩
            have h2 := congr_arg Subtype.val h1
            simp only [Submodule.coe_sum, SetLike.val_smul] at h2
            refine h2.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
            rw [hbW0_val j]
          have hall0 := hWU_kill (fun j => bW0.repr ⟨x, hxW⟩ j) (by rwa [← hrepr])
          rw [hrepr]
          exact (Submodule.mem_bot ℂ).mpr (Finset.sum_eq_zero fun j _ => by rw [hall0 j, zero_smul])
        have hU_dim_ge : n - k ≤ Module.finrank ℂ U := by
          let Ψ : (Fin n → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
            LinearMap.pi fun j : Fin k => φ.comp (f ^ j.1)
          have hkerΨ : LinearMap.ker Ψ = U := by
            ext x
            simp only [Ψ, U, LinearMap.mem_ker, LinearMap.pi_apply, Submodule.mem_iInf,
              LinearMap.comp_apply, funext_iff, Pi.zero_apply]
          have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
          have hle : Module.finrank ℂ (LinearMap.range Ψ) ≤ k := by
            simpa using Submodule.finrank_le (LinearMap.range Ψ)
          rw [hkerΨ, Module.finrank_fin_fun] at hrn
          omega
        have hWU_compl : IsCompl W U := by
          have hsup : W ⊔ U = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq W U
            rw [hWU_inf, finrank_bot, add_zero, hW_dim] at h1
            have hle : Module.finrank ℂ (W ⊔ U : Submodule ℂ (Fin n → ℂ)) ≤ n := by
              simpa using Submodule.finrank_le (W ⊔ U)
            rw [Module.finrank_fin_fun]
            omega
          exact ⟨disjoint_iff.mpr hWU_inf, codisjoint_iff.mpr hsup⟩
        have hU_dim : Module.finrank ℂ U = n - k := by
          have h1 := Submodule.finrank_add_eq_of_isCompl hWU_compl
          rw [hW_dim, Module.finrank_fin_fun] at h1
          omega
        have hU_lt : Module.finrank ℂ U < n := by omega
        have hsum_le : 1 + Module.finrank ℂ U / 2 ≤ n / 2 := by omega
        refine hasDiagPlusExtra_mono hsum_le ?_
        refine hasDiagPlusExtra_of_invariant_compl M W U hWU_compl hW_inv hU_inv ?_ ?_
        · intro n₁ bW
          have hn₁ : n₁ = k := by
            have := Module.finrank_eq_card_basis bW
            rw [hW_dim] at this; simpa using this.symm
          subst hn₁
          -- Matrix of M|_W in basis bW0 is jordanBlock k lam.
          have hmat0 : LinearMap.toMatrix bW0 bW0 (M.toLin'.restrict hW_inv) = jordanBlock k lam := by
            ext i j
            rw [LinearMap.toMatrix_apply]
            have hbj : (M.toLin'.restrict hW_inv) (bW0 j) =
                lam • bW0 j + if hj : j.1 = 0 then 0 else bW0 ⟨j.1 - 1, by omega⟩ := by
              apply Subtype.ext
              have hMx : M.mulVec (bvec j) = f (bvec j) + lam • bvec j := by simp [f, N]
              change M.mulVec (bW0 j).1 = lam • (bW0 j).1 +
                (if hj : j.1 = 0 then (0 : W) else bW0 ⟨j.1 - 1, by omega⟩).1
              rw [hbW0_val j, hMx, add_comm]
              congr 1
              split_ifs with hj
              · simp only [bvec, hj, Nat.sub_zero, ZeroMemClass.coe_zero]
                rw [← mul_apply_eq_comp, ← pow_succ', show k - 1 + 1 = k by omega, hfk0]
                rfl
              · rw [hbW0_val ⟨j.1 - 1, by omega⟩]
                simp only [bvec]
                rw [← mul_apply_eq_comp, ← pow_succ']
                congr 2; omega
            rw [hbj, map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
              Finsupp.single_apply, smul_eq_mul, jordanBlock, Matrix.of_apply]
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte, mul_one]
              split_ifs with hj
              · simp
              · have hne : i ≠ (⟨i.1 - 1, by omega⟩ : Fin k) := fun h => by
                  have := congr_arg Fin.val h; dsimp at this; omega
                rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne, add_zero]
            · have hji : j ≠ i := Ne.symm hij
              simp only [hij, hji, ↓reduceIte, mul_zero, zero_add]
              split_ifs with hj hsucc
              · omega
              · simp
              · have heq : (⟨j.1 - 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
                rw [heq, Module.Basis.repr_self, Finsupp.single_eq_same]
              · have hne : i ≠ (⟨j.1 - 1, by omega⟩ : Fin k) := fun h => by
                  have := congr_arg Fin.val h; dsimp at this; omega
                rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
          -- Conjugate from bW to bW0 via LinearMap.toMatrix id.
          let P : Matrix (Fin k) (Fin k) ℂ := LinearMap.toMatrix bW bW0 (LinearMap.id : W →ₗ[ℂ] W)
          let Q : Matrix (Fin k) (Fin k) ℂ := LinearMap.toMatrix bW0 bW (LinearMap.id : W →ₗ[ℂ] W)
          have hPQ : P * Q = 1 := by simp [P, Q]
          have hQP : Q * P = 1 := by simp [P, Q]
          have hPu : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
          have hQu : IsUnit Q := ⟨⟨Q, P, hQP, hPQ⟩, rfl⟩
          apply hasDiagPlusExtra_of_equiv P Q hPu hQu
          rw [Matrix.mul_one, hPQ]
          have hconj : P * LinearMap.toMatrix bW bW (M.toLin'.restrict hW_inv) * Q =
              LinearMap.toMatrix bW0 bW0 (M.toLin'.restrict hW_inv) := by
            simp [P, Q]
          rw [hconj, hmat0]
          exact hasDiagPlusExtra_one_jordan hk2 lam
        · intro n₂ bU
          have hn₂ : n₂ = Module.finrank ℂ U := by
            have := Module.finrank_eq_card_basis bU
            simpa using this.symm
          subst hn₂
          exact ih _ hU_lt _

/-- Every regular pencil `(A, B)` of `n × n` complex matrices satisfies `HasDiagPlusExtra A B (n / 2)`. -/
private lemma hasDiagPlusExtra_of_regular {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hreg : ∃ α β : ℂ, IsUnit (α • A + β • B)) :
    HasDiagPlusExtra A B (n / 2) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨1, 1, isUnit_one, isUnit_one, 0, 0, 0, 0, 0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rcases hreg with ⟨α, β, hU⟩
  by_cases hα : α ≠ 0
  · apply hasDiagPlusExtra_of_linComb α β 0 1 (by simpa using hα)
    rw [zero_smul, zero_add, one_smul]
    rcases hU with ⟨uM, huM⟩
    have hinv_u : IsUnit (↑uM⁻¹ : Matrix (Fin n) (Fin n) ℂ) := Units.isUnit uM⁻¹
    apply hasDiagPlusExtra_of_equiv (↑uM⁻¹ : Matrix (Fin n) (Fin n) ℂ) 1 hinv_u isUnit_one
    rw [← huM, Matrix.mul_one, Matrix.mul_one]
    have h1 : (↑uM⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (↑uM : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Units.inv_mul uM
    rw [h1]
    exact hasDiagPlusExtra_one_mat n _
  · push Not at hα
    subst hα
    rw [zero_smul, zero_add] at hU
    have hβ : β ≠ 0 := by
      intro h0
      subst h0
      rw [zero_smul] at hU
      have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn0)
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hU
      rw [Matrix.det_zero] at hdet
      exact not_isUnit_zero hdet
    apply hasDiagPlusExtra_of_linComb 0 β 1 0 (by simp [hβ])
    rw [zero_smul, zero_add, one_smul, zero_smul, add_zero]
    rcases hU with ⟨uM, huM⟩
    have hinv_u : IsUnit (↑uM⁻¹ : Matrix (Fin n) (Fin n) ℂ) := Units.isUnit uM⁻¹
    apply hasDiagPlusExtra_of_equiv (↑uM⁻¹ : Matrix (Fin n) (Fin n) ℂ) 1 hinv_u isUnit_one
    rw [← huM, Matrix.mul_one, Matrix.mul_one]
    have h1 : (↑uM⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (↑uM : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Units.inv_mul uM
    rw [h1]
    exact hasDiagPlusExtra_one_mat n _

/-! ### Part 4: Kronecker splitting, singular pair blocks, and general pencils -/

/-- Strict equivalence of two `p × q` complex matrix pencils. -/
private def PencilEquiv {p q : ℕ} (A B A' B' : Matrix (Fin p) (Fin q) ℂ) : Prop :=
  ∃ (P : Matrix (Fin p) (Fin p) ℂ) (Q : Matrix (Fin q) (Fin q) ℂ),
    IsUnit P ∧ IsUnit Q ∧ P * A * Q = A' ∧ P * B * Q = B'

private lemma pencilEquiv_refl {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℂ) :
    PencilEquiv A B A B :=
  ⟨1, 1, isUnit_one, isUnit_one, by simp, by simp⟩

private lemma pencilEquiv_symm {p q : ℕ} {A B A' B' : Matrix (Fin p) (Fin q) ℂ}
    (h : PencilEquiv A B A' B') : PencilEquiv A' B' A B := by
  rcases h with ⟨P, Q, ⟨uP, rfl⟩, ⟨uQ, rfl⟩, hA, hB⟩
  refine ⟨↑uP⁻¹, ↑uQ⁻¹, Units.isUnit uP⁻¹, Units.isUnit uQ⁻¹, ?_, ?_⟩
  · rw [← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · rw [← hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private lemma pencilEquiv_trans {p q : ℕ} {A B A' B' A'' B'' : Matrix (Fin p) (Fin q) ℂ}
    (h1 : PencilEquiv A B A' B') (h2 : PencilEquiv A' B' A'' B'') :
    PencilEquiv A B A'' B'' := by
  rcases h1 with ⟨P1, Q1, hP1, hQ1, hA1, hB1⟩
  rcases h2 with ⟨P2, Q2, hP2, hQ2, hA2, hB2⟩
  refine ⟨P2 * P1, Q1 * Q2, hP2.mul hP1, hQ1.mul hQ2, ?_, ?_⟩
  · calc P2 * P1 * A * (Q1 * Q2) = P2 * (P1 * A * Q1) * Q2 := by simp [Matrix.mul_assoc]
      _ = P2 * A' * Q2 := by rw [hA1]
      _ = A'' := hA2
  · calc P2 * P1 * B * (Q1 * Q2) = P2 * (P1 * B * Q1) * Q2 := by simp [Matrix.mul_assoc]
      _ = P2 * B' * Q2 := by rw [hB1]
      _ = B'' := hB2

private lemma pencilEquiv_transpose {p q : ℕ} {A B A' B' : Matrix (Fin p) (Fin q) ℂ}
    (h : PencilEquiv A B A' B') : PencilEquiv Aᵀ Bᵀ A'ᵀ B'ᵀ := by
  rcases h with ⟨P, Q, hP, hQ, hA, hB⟩
  refine ⟨Qᵀ, Pᵀ, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hQ
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hP
  · rw [← hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [← hB, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma hasDiagPlusExtra_of_pencilEquiv {n k : ℕ} {A B A' B' : Matrix (Fin n) (Fin n) ℂ}
    (h : PencilEquiv A B A' B') (h' : HasDiagPlusExtra A' B' k) :
    HasDiagPlusExtra A B k := by
  rcases h with ⟨P, Q, hP, hQ, hA, hB⟩
  rw [← hA, ← hB] at h'
  exact hasDiagPlusExtra_of_equiv P Q hP hQ h'

/-- Direct sum of two rectangular matrices on `Fin (p₁ + p₂) × Fin (q₁ + q₂)`. -/
private def rectBlockDiag {p₁ p₂ q₁ q₂ : ℕ}
    (M₁ : Matrix (Fin p₁) (Fin q₁) ℂ) (M₂ : Matrix (Fin p₂) (Fin q₂) ℂ) :
    Matrix (Fin (p₁ + p₂)) (Fin (q₁ + q₂)) ℂ :=
  (Matrix.fromBlocks M₁ 0 0 M₂).reindex finSumFinEquiv finSumFinEquiv

private lemma reindex_mul_reindex {m n p m' n' p' : Type*}
    [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') (ep : p ≃ p')
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    A.reindex em en * B.reindex en ep = (A * B).reindex em ep := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv en.symm _ _ fun k => by simp

private lemma rectBlockDiag_mul {p₁ p₂ q₁ q₂ r₁ r₂ : ℕ}
    (A₁ : Matrix (Fin p₁) (Fin q₁) ℂ) (A₂ : Matrix (Fin p₂) (Fin q₂) ℂ)
    (B₁ : Matrix (Fin q₁) (Fin r₁) ℂ) (B₂ : Matrix (Fin q₂) (Fin r₂) ℂ) :
    rectBlockDiag A₁ A₂ * rectBlockDiag B₁ B₂ = rectBlockDiag (A₁ * B₁) (A₂ * B₂) := by
  simp only [rectBlockDiag]
  rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]
  simp

private lemma rectBlockDiag_isUnit {p₁ p₂ : ℕ}
    {P₁ : Matrix (Fin p₁) (Fin p₁) ℂ} {P₂ : Matrix (Fin p₂) (Fin p₂) ℂ}
    (hP₁ : IsUnit P₁) (hP₂ : IsUnit P₂) :
    IsUnit (rectBlockDiag P₁ P₂) := by
  rcases hP₁ with ⟨u₁, rfl⟩
  rcases hP₂ with ⟨u₂, rfl⟩
  have h1 : rectBlockDiag (1 : Matrix (Fin p₁) (Fin p₁) ℂ) (1 : Matrix (Fin p₂) (Fin p₂) ℂ) = 1 := by
    ext i j
    simp only [rectBlockDiag, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply]
    · by_cases hij : i = j
      · subst hij; rw [hi] at hj; cases Sum.inl.inj hj; simp
      · have hne : i₁ ≠ j₁ := fun h => hij (finSumFinEquiv.symm.injective (by rw [hi, hj, h]))
        simp [hij, hne]
    · have hij : i ≠ j := fun h => by subst h; rw [hi] at hj; cases hj
      simp [hij]
    · have hij : i ≠ j := fun h => by subst h; rw [hi] at hj; cases hj
      simp [hij]
    · by_cases hij : i = j
      · subst hij; rw [hi] at hj; cases Sum.inr.inj hj; simp
      · have hne : i₂ ≠ j₂ := fun h => hij (finSumFinEquiv.symm.injective (by rw [hi, hj, h]))
        simp [hij, hne]
  refine ⟨⟨rectBlockDiag (↑u₁) (↑u₂), rectBlockDiag (↑u₁⁻¹) (↑u₂⁻¹), ?_, ?_⟩, rfl⟩
  · rw [rectBlockDiag_mul, Units.mul_inv, Units.mul_inv, h1]
  · rw [rectBlockDiag_mul, Units.inv_mul, Units.inv_mul, h1]

private lemma pencilEquiv_rectBlockDiag {p₁ p₂ q₁ q₂ : ℕ}
    {A₁ B₁ A₁' B₁' : Matrix (Fin p₁) (Fin q₁) ℂ}
    {A₂ B₂ A₂' B₂' : Matrix (Fin p₂) (Fin q₂) ℂ}
    (h₁ : PencilEquiv A₁ B₁ A₁' B₁') (h₂ : PencilEquiv A₂ B₂ A₂' B₂') :
    PencilEquiv (rectBlockDiag A₁ A₂) (rectBlockDiag B₁ B₂)
      (rectBlockDiag A₁' A₂') (rectBlockDiag B₁' B₂') := by
  rcases h₁ with ⟨P₁, Q₁, hP₁, hQ₁, hA₁, hB₁⟩
  rcases h₂ with ⟨P₂, Q₂, hP₂, hQ₂, hA₂, hB₂⟩
  refine ⟨rectBlockDiag P₁ P₂, rectBlockDiag Q₁ Q₂,
    rectBlockDiag_isUnit hP₁ hP₂, rectBlockDiag_isUnit hQ₁ hQ₂, ?_, ?_⟩
  · rw [rectBlockDiag_mul, rectBlockDiag_mul, hA₁, hA₂]
  · rw [rectBlockDiag_mul, rectBlockDiag_mul, hB₁, hB₂]

private lemma pencilEquiv_reindex {p q : ℕ} (eP : Fin p ≃ Fin p) (eQ : Fin q ≃ Fin q)
    (A B : Matrix (Fin p) (Fin q) ℂ) :
    PencilEquiv A B (A.reindex eP eQ) (B.reindex eP eQ) := by
  let P : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j => if eP j = i then 1 else 0
  let Pinv : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j => if eP i = j then 1 else 0
  let Q : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => if eQ i = j then 1 else 0
  let Qinv : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => if eQ j = i then 1 else 0
  have hP : IsUnit P := by
    refine ⟨⟨P, Pinv, ?_, ?_⟩, rfl⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, P, Pinv, Matrix.one_apply]
      rw [Finset.sum_eq_single (eP.symm i)]
      · simp
      · intro k _ hk
        have : eP k ≠ i := fun h => hk (eP.injective (by simpa using h))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, P, Pinv, Matrix.one_apply]
      rw [Finset.sum_eq_single (eP i)]
      · simp [eq_comm]
      · intro k _ hk
        have : eP i ≠ k := fun h => hk h.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hQ : IsUnit Q := by
    refine ⟨⟨Q, Qinv, ?_, ?_⟩, rfl⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Q, Qinv, Matrix.one_apply]
      rw [Finset.sum_eq_single (eQ i)]
      · simp [eq_comm]
      · intro k _ hk
        have : eQ i ≠ k := fun h => hk h.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Q, Qinv, Matrix.one_apply]
      rw [Finset.sum_eq_single (eQ.symm i)]
      · simp
      · intro k _ hk
        have : eQ k ≠ i := fun h => hk (eQ.injective (by simpa using h))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hmul : ∀ M : Matrix (Fin p) (Fin q) ℂ, P * M * Q = M.reindex eP eQ := by
    intro M
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, P, Q, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (eQ.symm j)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (eP.symm i)]
      · simp
      · intro k _ hk
        have : eP k ≠ i := fun h => hk (eP.injective (by simpa using h))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      have : eQ k ≠ j := fun h => hk (eQ.injective (by simpa using h))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨P, Q, hP, hQ, hmul A, hmul B⟩

/-- Right Kronecker minimal index block `L_e` (`e × (e + 1)`):
`A_e(i, j) = -1` if `j = i + 1` else `0`; `B_e(i, j) = 1` if `j = i` else `0`. -/
private def kronA (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) ℂ :=
  Matrix.of fun i j => if j.1 = i.1 + 1 then (-1 : ℂ) else 0

private def kronB (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) ℂ :=
  Matrix.of fun i j => if j.1 = i.1 then (1 : ℂ) else 0

/-- Transposed Vandermonde matrix `V(i, j) = (j : ℂ) ^ i`, invertible for all `m`. -/
private def natVandermonde (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => (j.1 : ℂ) ^ i.1

private lemma natVandermonde_isUnit (m : ℕ) : IsUnit (natVandermonde m) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose]
  have hT : (natVandermonde m)ᵀ = Matrix.vandermonde (fun j : Fin m => (j.1 : ℂ)) := by
    ext j i
    simp [natVandermonde, Matrix.vandermonde]
  rw [hT, Matrix.det_vandermonde, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [Finset.mem_Ioi] at hj
  intro hsub
  have heq : (j.1 : ℂ) = (i.1 : ℂ) := sub_eq_zero.mp hsub
  have hnat : j.1 = i.1 := Nat.cast_injective heq
  exact absurd (Fin.ext hnat) (ne_of_gt hj)

/-- `kronA e * natVandermonde (e + 1)` scales column `j` of the top `e` rows by `-(j : ℂ)`. -/
private lemma kronA_mul_natVandermonde (e : ℕ) (i : Fin e) (j : Fin (e + 1)) :
    (kronA e * natVandermonde (e + 1)) i j = -(j.1 : ℂ) * (j.1 : ℂ) ^ i.1 := by
  simp only [Matrix.mul_apply, kronA, natVandermonde, Matrix.of_apply]
  rw [Finset.sum_eq_single i.succ]
  · simp [pow_succ, mul_comm]
  · intro k _ hk
    have : k.1 ≠ i.1 + 1 := fun h => hk (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `kronB e * natVandermonde (e + 1)` equals the top `e` rows of `natVandermonde (e + 1)`. -/
private lemma kronB_mul_natVandermonde (e : ℕ) (i : Fin e) (j : Fin (e + 1)) :
    (kronB e * natVandermonde (e + 1)) i j = (j.1 : ℂ) ^ i.1 := by
  simp only [Matrix.mul_apply, kronB, natVandermonde, Matrix.of_apply]
  rw [Finset.sum_eq_single i.castSucc]
  · simp
  · intro k _ hk
    have : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For `e ≥ 1`, `(kronA e, kronB e)` is reduced by `(natVandermonde e)⁻¹` on the left and
`natVandermonde (e + 1)` on the right to `e` diagonal entries plus 1 rank-1 column. -/
private lemma kronRight_diag_plus_one (e : ℕ) :
    ∃ (P : Matrix (Fin e) (Fin e) ℂ) (Q : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ)
      (u : Fin e → ℂ),
      IsUnit P ∧ IsUnit Q ∧
      (∀ i : Fin e, ∀ j : Fin (e + 1),
        (P * kronA e * Q) i j =
          (if j.1 = i.1 then -(i.1 : ℂ) else 0) + (-(e : ℂ)) * u i * (if j.1 = e then 1 else 0)) ∧
      (∀ i : Fin e, ∀ j : Fin (e + 1),
        (P * kronB e * Q) i j =
          (if j.1 = i.1 then (1 : ℂ) else 0) + (1 : ℂ) * u i * (if j.1 = e then 1 else 0)) := by
  rcases natVandermonde_isUnit e with ⟨uW, huW⟩
  let P : Matrix (Fin e) (Fin e) ℂ := ↑uW⁻¹
  let Q : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ := natVandermonde (e + 1)
  let u : Fin e → ℂ := P *ᵥ (fun k : Fin e => (e : ℂ) ^ k.1)
  have hPW : P * natVandermonde e = 1 := by
    rw [← huW]; exact Units.inv_mul uW
  refine ⟨P, Q, u, Units.isUnit uW⁻¹, natVandermonde_isUnit (e + 1), ?_, ?_⟩
  · intro i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hsum : ∑ k : Fin e, P i k * (kronA e * Q) k j =
        -(j.1 : ℂ) * ∑ k : Fin e, P i k * (j.1 : ℂ) ^ k.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [kronA_mul_natVandermonde]; ring
    rw [hsum]
    by_cases hj : j.1 < e
    · have hjne : j.1 ≠ e := by omega
      let j' : Fin e := ⟨j.1, hj⟩
      have hcol : ∑ k : Fin e, P i k * (j.1 : ℂ) ^ k.1 = (1 : Matrix (Fin e) (Fin e) ℂ) i j' := by
        rw [← hPW, Matrix.mul_apply]
        rfl
      rw [hcol, Matrix.one_apply]
      simp only [hjne, ↓reduceIte, mul_zero, add_zero]
      by_cases hij : i = j'
      · subst hij; simp [j']
      · have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
        simp [hij, hne]
    · have hje : j.1 = e := by omega
      have hene : e ≠ i.1 := by omega
      simp only [hje, hene, ↓reduceIte, zero_add, mul_one]
      rfl
  · intro i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hsum : ∑ k : Fin e, P i k * (kronB e * Q) k j =
        ∑ k : Fin e, P i k * (j.1 : ℂ) ^ k.1 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [kronB_mul_natVandermonde]
    rw [hsum]
    by_cases hj : j.1 < e
    · have hjne : j.1 ≠ e := by omega
      let j' : Fin e := ⟨j.1, hj⟩
      have hcol : ∑ k : Fin e, P i k * (j.1 : ℂ) ^ k.1 = (1 : Matrix (Fin e) (Fin e) ℂ) i j' := by
        rw [← hPW, Matrix.mul_apply]
        rfl
      rw [hcol, Matrix.one_apply]
      simp only [hjne, ↓reduceIte, mul_zero, add_zero]
      by_cases hij : i = j'
      · subst hij; simp [j']
      · have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
        simp [hij, hne]
    · have hje : j.1 = e := by omega
      have hene : e ≠ i.1 := by omega
      simp only [hje, hene, ↓reduceIte, zero_add, mul_one, one_mul]
      rfl

/-- Paired singular Kronecker block `L_e ⊕ L_h^T` of size `(e + h + 1) × (e + h + 1)`. -/
private def kronPairA (e h : ℕ) : Matrix (Fin (e + h + 1)) (Fin (e + h + 1)) ℂ :=
  (Matrix.fromBlocks (kronA e) 0 0 (kronA h)ᵀ).reindex
    (finSumFinEquiv.trans (finCongr (by omega)))
    (finSumFinEquiv.trans (finCongr (by omega)))

private def kronPairB (e h : ℕ) : Matrix (Fin (e + h + 1)) (Fin (e + h + 1)) ℂ :=
  (Matrix.fromBlocks (kronB e) 0 0 (kronB h)ᵀ).reindex
    (finSumFinEquiv.trans (finCongr (by omega)))
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Explicit `3 × 3` proof for `L_1 ⊕ L_1^T`: `HasDiagPlusExtra (kronPairA 1 1) (kronPairB 1 1) 1`. -/
private lemma hasDiagPlusExtra_kronPair_one_one :
    HasDiagPlusExtra (kronPairA 1 1) (kronPairB 1 1) 1 := by
  let P : Matrix (Fin 3) (Fin 3) ℂ := ![![0, 0, 1 / 2], ![1, -1, 1], ![0, -1, 1 / 2]]
  let Pinv : Matrix (Fin 3) (Fin 3) ℂ := ![![-1, 1, -1], ![1, 0, -1], ![2, 0, 0]]
  let Q : Matrix (Fin 3) (Fin 3) ℂ := ![![0, 1, -2], ![1, -1, 1], ![0, 0, -2]]
  let Qinv : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 1, -1 / 2], ![1, 0, -1], ![0, 0, -1 / 2]]
  have hP : IsUnit P := by
    refine ⟨⟨P, Pinv, ?_, ?_⟩, rfl⟩
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [P, Pinv]
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [P, Pinv]
  have hQ : IsUnit Q := by
    refine ⟨⟨Q, Qinv, ?_, ?_⟩, rfl⟩
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [Q, Qinv]
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [Q, Qinv]
  -- u0 = -(P *ᵥ ![0, 1, 2]) = ![-1, -1, 0], v0 = Qᵀ *ᵥ ![1, 1, 0] = ![1, 0, -1]
  let u : Fin 1 → Fin 3 → ℂ := fun _ => ![-1, -1, 0]
  let v : Fin 1 → Fin 3 → ℂ := fun _ => ![1, 0, -1]
  let cA : Fin 1 → ℂ := fun _ => 1
  let cB : Fin 1 → ℂ := fun _ => 0
  let dA : Fin 3 → ℂ := ![1, 1, 1]
  let dB : Fin 3 → ℂ := ![0, 1, 2]
  let A11 : Matrix (Fin 3) (Fin 3) ℂ := ![![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]
  let B11 : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]]
  have hA_eq : kronPairA 1 1 = A11 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kronPairA, kronA, A11, finSumFinEquiv, Fin.addCases]
  have hB_eq : kronPairB 1 1 = B11 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kronPairB, kronB, B11, finSumFinEquiv, Fin.addCases]
  refine ⟨P, Q, hP, hQ, u, v, dA, dB, cA, cB, ?_, ?_⟩
  · rw [hA_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.smul_apply, smul_eq_mul, rankOneMat, Matrix.of_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [P, Q, A11, dA, cA, u, v]
  · rw [hB_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.smul_apply, smul_eq_mul, rankOneMat, Matrix.of_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [P, Q, B11, dB, cB, u, v]

/-- Every paired singular Kronecker block `L_e ⊕ L_h^T` of size `d = e + h + 1` satisfies
`HasDiagPlusExtra (kronPairA e h) (kronPairB e h) (d / 2)`. -/
private lemma hasDiagPlusExtra_kronPair (e h : ℕ) :
    HasDiagPlusExtra (kronPairA e h) (kronPairB e h) ((e + h + 1) / 2) := by
  -- General decomposition with `(if e = 0 then 0 else 1) + (if h = 0 then 0 else 1)` extras,
  -- except when `e = 1, h = 1` where we use `hasDiagPlusExtra_kronPair_one_one`.
  by_cases h11 : e = 1 ∧ h = 1
  · rcases h11 with ⟨rfl, rfl⟩
    exact hasDiagPlusExtra_kronPair_one_one
  -- For `e = 0, h = 0`, both matrices are `0` on `Fin 1`.
  by_cases h00 : e = 0 ∧ h = 0
  · rcases h00 with ⟨rfl, rfl⟩
    refine ⟨1, 1, isUnit_one, isUnit_one, 0, 0, 0, 0, 0, 0, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      simp [kronPairA, kronA, finSumFinEquiv, Fin.addCases]
    · ext i j; fin_cases i; fin_cases j
      simp [kronPairB, kronB, finSumFinEquiv, Fin.addCases]
  -- Obtain the reduced forms for `L_e` and `L_h`.
  obtain ⟨Pe, Qe, ue, hPe, hQe, hAe, hBe⟩ := kronRight_diag_plus_one e
  obtain ⟨Ph, Qh, uh, hPh, hQh, hAh, hBh⟩ := kronRight_diag_plus_one h
  -- Note `Qhᵀ` has size `(h + 1) × (h + 1)` and `Phᵀ` has size `h × h`.
  -- Permute rows of `L_h^T` so that its last row (index `h`, the extra row) moves to index `0`!
  let rot : Fin (h + 1) ≃ Fin (h + 1) :=
    { toFun := fun i => if h0 : i.1 = 0 then Fin.last h else ⟨i.1 - 1, by omega⟩
      invFun := fun i => if hl : i.1 = h then 0 else ⟨i.1 + 1, by omega⟩
      left_inv := fun i => by
        ext; dsimp
        have hi := i.2
        by_cases h1 : i.1 = 0
        · simp [h1]
        · have h2 : i.1 - 1 ≠ h := by omega
          simp [h1, h2]; omega
      right_inv := fun i => by
        ext; dsimp
        have hi := i.2
        by_cases h1 : i.1 = h
        · simp [h1]
        · simp [h1] }
  let QhT_rot : Matrix (Fin (h + 1)) (Fin (h + 1)) ℂ :=
    Matrix.of fun i j => Qh j (rot i)
  have hQhT_rot : IsUnit QhT_rot := by
    let P_rot : Matrix (Fin (h + 1)) (Fin (h + 1)) ℂ :=
      Matrix.of fun i j => if rot i = j then 1 else 0
    let P_rot_inv : Matrix (Fin (h + 1)) (Fin (h + 1)) ℂ :=
      Matrix.of fun i j => if rot j = i then 1 else 0
    have hProt : IsUnit P_rot := by
      refine ⟨⟨P_rot, P_rot_inv, ?_, ?_⟩, rfl⟩
      · ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, P_rot, P_rot_inv, Matrix.one_apply]
        rw [Finset.sum_eq_single (rot i)]
        · simp [eq_comm]
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, P_rot, P_rot_inv, Matrix.one_apply]
        rw [Finset.sum_eq_single (rot.symm i)]
        · simp
        · intro k _ hk
          have : rot k ≠ i := fun h => hk (rot.injective (by simpa using h))
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    have hQhT : IsUnit Qhᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      exact hQh
    have hmul : P_rot * Qhᵀ = QhT_rot := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, P_rot, QhT_rot, Matrix.transpose_apply]
      rw [Finset.sum_eq_single (rot i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [← hmul]
    exact hProt.mul hQhT
  have hPhT : IsUnit Phᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hPh
  let eRow : Fin e ⊕ Fin (h + 1) ≃ Fin (e + h + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let eCol : Fin (e + 1) ⊕ Fin h ≃ Fin (e + h + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let P : Matrix (Fin (e + h + 1)) (Fin (e + h + 1)) ℂ :=
    (Matrix.fromBlocks Pe 0 0 QhT_rot).reindex eRow eRow
  let Q : Matrix (Fin (e + h + 1)) (Fin (e + h + 1)) ℂ :=
    (Matrix.fromBlocks Qe 0 0 Phᵀ).reindex eCol eCol
  have hP : IsUnit P := by
    have h1 : IsUnit (Matrix.fromBlocks Pe 0 0 QhT_rot) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hPe).mul ((Matrix.isUnit_iff_isUnit_det _).mp hQhT_rot)
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
    exact h1
  have hQ : IsUnit Q := by
    have h1 : IsUnit (Matrix.fromBlocks Qe 0 0 Phᵀ) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hQe).mul ((Matrix.isUnit_iff_isUnit_det _).mp hPhT)
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
    exact h1
  -- Compute `P * kronPairA e h * Q` and `P * kronPairB e h * Q` explicitly.
  have hPAQ : P * kronPairA e h * Q =
      (Matrix.fromBlocks (Pe * kronA e * Qe) 0 0 (QhT_rot * (kronA h)ᵀ * Phᵀ)).reindex eRow eCol := by
    simp only [P, Q, kronPairA]
    rw [reindex_mul_reindex, reindex_mul_reindex,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hPBQ : P * kronPairB e h * Q =
      (Matrix.fromBlocks (Pe * kronB e * Qe) 0 0 (QhT_rot * (kronB h)ᵀ * Phᵀ)).reindex eRow eCol := by
    simp only [P, Q, kronPairB]
    rw [reindex_mul_reindex, reindex_mul_reindex,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hQhA : ∀ i : Fin (h + 1), ∀ j : Fin h,
      (QhT_rot * (kronA h)ᵀ * Phᵀ) i j =
        (if i.1 = j.1 + 1 then -(j.1 : ℂ) else 0) +
          (-(h : ℂ)) * (if i.1 = 0 then 1 else 0) * uh j := by
    intro i j
    have h1 : (QhT_rot * (kronA h)ᵀ * Phᵀ) i j = (Ph * kronA h * Qh) j (rot i) := by
      calc (QhT_rot * (kronA h)ᵀ * Phᵀ) i j
          = ∑ k : Fin h, (∑ l : Fin (h + 1), Qh l (rot i) * kronA h k l) * Ph j k := by
            simp [Matrix.mul_apply, QhT_rot]
        _ = ∑ k : Fin h, Ph j k * (∑ l : Fin (h + 1), kronA h k l * Qh l (rot i)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_comm]; congr 1
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        _ = (Ph * kronA h * Qh) j (rot i) := by
            rw [Matrix.mul_assoc]; simp [Matrix.mul_apply]
    rw [h1, hAh j (rot i)]
    by_cases hi0 : i.1 = 0
    · have hrot : (rot i).1 = h := by
        change (if i.1 = 0 then Fin.last h else ⟨i.1 - 1, _⟩).1 = h
        simp [hi0]
      have hne1 : h ≠ j.1 := by omega
      simp [hi0, hrot, hne1]
    · have hrot : (rot i).1 = i.1 - 1 := by
        change (if i.1 = 0 then Fin.last h else ⟨i.1 - 1, _⟩).1 = i.1 - 1
        simp [hi0]
      have hne : (rot i).1 ≠ h := by omega
      have hiff : (rot i).1 = j.1 ↔ i.1 = j.1 + 1 := by omega
      simp only [hi0, hne, ↓reduceIte, mul_zero, zero_mul, add_zero]
      by_cases hij : i.1 = j.1 + 1
      · simp [hij, hiff.mpr hij]
      · simp [hij, mt hiff.mp hij]
  have hQhB : ∀ i : Fin (h + 1), ∀ j : Fin h,
      (QhT_rot * (kronB h)ᵀ * Phᵀ) i j =
        (if i.1 = j.1 + 1 then (1 : ℂ) else 0) +
          (1 : ℂ) * (if i.1 = 0 then 1 else 0) * uh j := by
    intro i j
    have h1 : (QhT_rot * (kronB h)ᵀ * Phᵀ) i j = (Ph * kronB h * Qh) j (rot i) := by
      calc (QhT_rot * (kronB h)ᵀ * Phᵀ) i j
          = ∑ k : Fin h, (∑ l : Fin (h + 1), Qh l (rot i) * kronB h k l) * Ph j k := by
            simp [Matrix.mul_apply, QhT_rot]
        _ = ∑ k : Fin h, Ph j k * (∑ l : Fin (h + 1), kronB h k l * Qh l (rot i)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_comm]; congr 1
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        _ = (Ph * kronB h * Qh) j (rot i) := by
            rw [Matrix.mul_assoc]; simp [Matrix.mul_apply]
    rw [h1, hBh j (rot i)]
    by_cases hi0 : i.1 = 0
    · have hrot : (rot i).1 = h := by
        change (if i.1 = 0 then Fin.last h else ⟨i.1 - 1, _⟩).1 = h
        simp [hi0]
      have hne1 : h ≠ j.1 := by omega
      simp [hi0, hrot, hne1]
    · have hrot : (rot i).1 = i.1 - 1 := by
        change (if i.1 = 0 then Fin.last h else ⟨i.1 - 1, _⟩).1 = i.1 - 1
        simp [hi0]
      have hne : (rot i).1 ≠ h := by omega
      have hiff : (rot i).1 = j.1 ↔ i.1 = j.1 + 1 := by omega
      simp only [hi0, hne, ↓reduceIte, mul_zero, zero_mul, add_zero]
      by_cases hij : i.1 = j.1 + 1
      · simp [hij, hiff.mpr hij]
      · simp [hij, mt hiff.mp hij]
  -- Define the diagonal vectors and two rank-1 extras on `Fin (e + h + 1)`.
  let dA : Fin (e + h + 1) → ℂ := fun i =>
    if i.1 < e then -(i.1 : ℂ)
    else if i.1 = e then 0
    else -((i.1 - e - 1 : ℕ) : ℂ)
  let dB : Fin (e + h + 1) → ℂ := fun i =>
    if i.1 = e then 0 else 1
  let u1 : Fin (e + h + 1) → ℂ := fun i => if hi : i.1 < e then ue ⟨i.1, hi⟩ else 0
  let v1 : Fin (e + h + 1) → ℂ := fun j => if j.1 = e then 1 else 0
  let u2 : Fin (e + h + 1) → ℂ := fun i => if i.1 = e then 1 else 0
  let v2 : Fin (e + h + 1) → ℂ := fun j => if hj : e < j.1 then uh ⟨j.1 - e - 1, by omega⟩ else 0
  have heCol_inl : ∀ j : Fin (e + h + 1), (hj : j.1 < e + 1) →
      eCol.symm j = Sum.inl ⟨j.1, hj⟩ := fun j hj => by
    apply eCol.injective
    simp only [eCol, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_left,
      finCongr_apply, Fin.ext_iff, Fin.val_cast, Fin.val_castAdd]
  have heCol_inr : ∀ j : Fin (e + h + 1), (hj : ¬ j.1 < e + 1) →
      eCol.symm j = Sum.inr ⟨j.1 - (e + 1), by omega⟩ := fun j hj => by
    apply eCol.injective
    simp only [eCol, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd]
    omega
  have heRow_inl : ∀ i : Fin (e + h + 1), (hi : i.1 < e) →
      eRow.symm i = Sum.inl ⟨i.1, hi⟩ := fun i hi => by
    apply eRow.injective
    simp only [eRow, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_left,
      finCongr_apply, Fin.ext_iff, Fin.val_cast, Fin.val_castAdd]
  have heRow_inr : ∀ i : Fin (e + h + 1), (hi : ¬ i.1 < e) →
      eRow.symm i = Sum.inr ⟨i.1 - e, by omega⟩ := fun i hi => by
    apply eRow.injective
    simp only [eRow, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd]
    omega
  have hPAQ_eq : P * kronPairA e h * Q =
      Matrix.diagonal dA + (-(e : ℂ)) • rankOneMat u1 v1 + (-(h : ℂ)) • rankOneMat u2 v2 := by
    rw [hPAQ]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat, Matrix.of_apply]
    by_cases hi : i.1 < e
    · rw [heRow_inl i hi]
      by_cases hj : j.1 < e + 1
      · rw [heCol_inl j hj, Matrix.fromBlocks_apply₁₁, hAe]
        have hi_ne : i.1 ≠ e := by omega
        have hj_not : ¬ e < j.1 := by omega
        simp only [dA, u1, v1, u2, v2, hi, hi_ne, hj_not, ↓reduceIte, zero_mul, mul_zero, add_zero]
        by_cases hij : i = j
        · subst hij; simp [hi_ne]
        · have hne1 : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
          simp [hij, hne1]
      · rw [heCol_inr j hj, Matrix.fromBlocks_apply₁₂]
        have hi_ne : i.1 ≠ e := by omega
        have hj_ne : j.1 ≠ e := by omega
        have hij : i ≠ j := fun h => by subst h; omega
        simp [dA, u1, v1, u2, v2, hi, hi_ne, hj_ne, hij]
    · rw [heRow_inr i hi]
      by_cases hj : j.1 < e + 1
      · rw [heCol_inl j hj, Matrix.fromBlocks_apply₂₁]
        have hj_not : ¬ e < j.1 := by omega
        by_cases hij : i = j
        · subst hij
          have hie : i.1 = e := by omega
          simp [dA, u1, v1, u2, v2, hie]
        · simp [dA, u1, v1, u2, v2, hi, hj_not, hij]
      · rw [heCol_inr j hj, Matrix.fromBlocks_apply₂₂, hQhA]
        have hj_gt : e < j.1 := by omega
        have hj_ne : j.1 ≠ e := by omega
        have hsub0 : i.1 - e = 0 ↔ i.1 = e := by omega
        have hsub1 : i.1 - e = j.1 - (e + 1) + 1 ↔ i = j := by
          rw [Fin.ext_iff]; omega
        simp only [dA, u1, v1, u2, v2, hi, hj_gt, hj_ne, ↓reduceIte, mul_zero, add_zero]
        by_cases hij : i = j
        · subst hij
          have hie : i.1 ≠ e := by omega
          simp [hie, hsub1.mpr rfl]
        · have hidx : (⟨j.1 - (e + 1), by omega⟩ : Fin h) = ⟨j.1 - e - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          by_cases hie : i.1 = e
          · simp [hij, hie, hidx]
          · simp [hij, hie, mt hsub0.mp hie, mt hsub1.mp hij]
  have hPBQ_eq : P * kronPairB e h * Q =
      Matrix.diagonal dB + (1 : ℂ) • rankOneMat u1 v1 + (1 : ℂ) • rankOneMat u2 v2 := by
    rw [hPBQ]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat, Matrix.of_apply, one_mul]
    by_cases hi : i.1 < e
    · rw [heRow_inl i hi]
      by_cases hj : j.1 < e + 1
      · rw [heCol_inl j hj, Matrix.fromBlocks_apply₁₁, hBe]
        have hi_ne : i.1 ≠ e := by omega
        have hj_not : ¬ e < j.1 := by omega
        simp only [dB, u1, v1, u2, v2, hi, hi_ne, hj_not, ↓reduceIte, zero_mul, add_zero, one_mul]
        by_cases hij : i = j
        · subst hij; simp [hi_ne]
        · have hne1 : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
          simp [hij, hne1]
      · rw [heCol_inr j hj, Matrix.fromBlocks_apply₁₂]
        have hi_ne : i.1 ≠ e := by omega
        have hj_ne : j.1 ≠ e := by omega
        have hij : i ≠ j := fun h => by subst h; omega
        simp [dB, u1, v1, u2, v2, hi, hi_ne, hj_ne, hij]
    · rw [heRow_inr i hi]
      by_cases hj : j.1 < e + 1
      · rw [heCol_inl j hj, Matrix.fromBlocks_apply₂₁]
        have hj_not : ¬ e < j.1 := by omega
        by_cases hij : i = j
        · subst hij
          have hie : i.1 = e := by omega
          simp [dB, u1, v1, u2, v2, hie]
        · simp [dB, u1, v1, u2, v2, hi, hj_not, hij]
      · rw [heCol_inr j hj, Matrix.fromBlocks_apply₂₂, hQhB]
        have hj_gt : e < j.1 := by omega
        have hj_ne : j.1 ≠ e := by omega
        have hsub0 : i.1 - e = 0 ↔ i.1 = e := by omega
        have hsub1 : i.1 - e = j.1 - (e + 1) + 1 ↔ i = j := by
          rw [Fin.ext_iff]; omega
        simp only [dB, u1, v1, u2, v2, hi, hj_gt, hj_ne, ↓reduceIte, mul_zero, add_zero, one_mul]
        by_cases hij : i = j
        · subst hij
          have hie : i.1 ≠ e := by omega
          simp [hie, hsub1.mpr rfl]
        · have hidx : (⟨j.1 - (e + 1), by omega⟩ : Fin h) = ⟨j.1 - e - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          by_cases hie : i.1 = e
          · simp [hij, hie, hidx]
          · simp [hij, hie, mt hsub0.mp hie, mt hsub1.mp hij]
  -- Now finish by case split on whether `e = 0`, `h = 0`, or both `≥ 1` (hence `e + h ≥ 3`).
  by_cases he0 : e = 0
  · have hh1 : 1 ≤ h := by omega
    have h1le : 1 ≤ (e + h + 1) / 2 := by omega
    apply hasDiagPlusExtra_mono h1le
    have hu1 : u1 = 0 := by ext i; simp [u1, he0]
    refine ⟨P, Q, hP, hQ, fun _ => u2, fun _ => v2, dA, dB, fun _ => -(h : ℂ), fun _ => 1, ?_, ?_⟩
    · rw [hPAQ_eq, hu1]; ext i j; simp [rankOneMat]
    · rw [hPBQ_eq, hu1]; ext i j; simp [rankOneMat]
  · by_cases hh0 : h = 0
    · have he1 : 1 ≤ e := by omega
      have h1le : 1 ≤ (e + h + 1) / 2 := by omega
      apply hasDiagPlusExtra_mono h1le
      have hv2 : v2 = 0 := by
        ext j; have := j.2; simp only [v2, Pi.zero_apply]
        split_ifs with hj
        · omega
        · rfl
      refine ⟨P, Q, hP, hQ, fun _ => u1, fun _ => v1, dA, dB, fun _ => -(e : ℂ), fun _ => 1, ?_, ?_⟩
      · rw [hPAQ_eq, hv2]; ext i j; simp [rankOneMat]
      · rw [hPBQ_eq, hv2]; ext i j; simp [rankOneMat]
    · have h2le : 2 ≤ (e + h + 1) / 2 := by omega
      apply hasDiagPlusExtra_mono h2le
      refine ⟨P, Q, hP, hQ, ![u1, u2], ![v1, v2], dA, dB,
        ![-(e : ℂ), -(h : ℂ)], ![1, 1], ?_, ?_⟩
      · rw [hPAQ_eq, Fin.sum_univ_two]; simp [add_assoc]
      · rw [hPBQ_eq, Fin.sum_univ_two]; simp [add_assoc]

/-- `HasRightKerPoly A B e` asserts the existence of a nonzero degree-`≤ e` polynomial vector
`v(t) = ∑_{j=0}^e t^j v_j` satisfying `(A + t B) v(t) = 0`. -/
private def HasRightKerPoly {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℂ) (e : ℕ) : Prop :=
  ∃ v : Fin (e + 1) → Fin q → ℂ,
    (∃ j, v j ≠ 0) ∧
    A *ᵥ v 0 = 0 ∧
    (∀ i : Fin e, A *ᵥ v i.succ + B *ᵥ v i.castSucc = 0) ∧
    B *ᵥ v (Fin.last e) = 0

private lemma hasRightKerPoly_of_pencilEquiv {p q e : ℕ} {A B A' B' : Matrix (Fin p) (Fin q) ℂ}
    (h : PencilEquiv A B A' B') (hk : HasRightKerPoly A B e) :
    HasRightKerPoly A' B' e := by
  rcases h with ⟨P, Q, ⟨uP, rfl⟩, ⟨uQ, rfl⟩, hA, hB⟩
  rcases hk with ⟨v, ⟨j₀, hj₀⟩, h0, hstep, hlast⟩
  let Qinv : Matrix (Fin q) (Fin q) ℂ := ↑uQ⁻¹
  refine ⟨fun j => Qinv *ᵥ v j, ⟨j₀, ?_⟩, ?_, ?_, ?_⟩
  · intro hzero
    dsimp only at hzero
    apply hj₀
    calc v j₀ = (1 : Matrix (Fin q) (Fin q) ℂ) *ᵥ v j₀ := (Matrix.one_mulVec _).symm
      _ = ((↑uQ : Matrix (Fin q) (Fin q) ℂ) * Qinv) *ᵥ v j₀ := by rw [Units.mul_inv]
      _ = (↑uQ : Matrix (Fin q) (Fin q) ℂ) *ᵥ (Qinv *ᵥ v j₀) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  · rw [← hA, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  · intro i
    rw [← hA, ← hB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Units.mul_inv, Matrix.mul_one, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
      hstep i, Matrix.mulVec_zero]
  · rw [← hB, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, hlast, Matrix.mulVec_zero]

private lemma hasRightKerPoly_minimal_endpoints {p q e : ℕ} {A B : Matrix (Fin p) (Fin q) ℂ}
    (v : Fin (e + 1) → Fin q → ℂ)
    (hne : ∃ j, v j ≠ 0)
    (h0 : A *ᵥ v 0 = 0)
    (hstep : ∀ i : Fin e, A *ᵥ v i.succ + B *ᵥ v i.castSucc = 0)
    (hlast : B *ᵥ v (Fin.last e) = 0)
    (hmin : ∀ e' < e, ¬ HasRightKerPoly A B e') :
    v 0 ≠ 0 ∧ v (Fin.last e) ≠ 0 := by
  constructor
  · intro hv0
    cases e with
    | zero =>
      rcases hne with ⟨j, hj⟩
      rw [Fin.eq_zero j] at hj
      exact hj hv0
    | succ e' =>
      apply hmin e' (Nat.lt_succ_self e')
      refine ⟨fun j => v j.succ, ?_, ?_, ?_, ?_⟩
      · rcases hne with ⟨j, hj⟩
        exact Fin.cases (fun h => absurd hv0 h) (fun k h => ⟨k, h⟩) j hj
      · have hs := hstep 0
        rw [Fin.castSucc_zero, hv0, Matrix.mulVec_zero, add_zero] at hs
        exact hs
      · intro i
        exact hstep i.succ
      · exact hlast
  · intro hvl
    cases e with
    | zero =>
      rcases hne with ⟨j, hj⟩
      rw [Fin.eq_zero j] at hj
      exact hj hvl
    | succ e' =>
      apply hmin e' (Nat.lt_succ_self e')
      refine ⟨fun j => v j.castSucc, ?_, ?_, ?_, ?_⟩
      · rcases hne with ⟨j, hj⟩
        by_cases hjl : j = Fin.last (e' + 1)
        · subst hjl; exact absurd hvl hj
        · exact ⟨⟨j.1, by have := j.2; have : j.1 ≠ e' + 1 := fun h => hjl (Fin.ext h); omega⟩, hj⟩
      · exact h0
      · intro i
        exact hstep i.castSucc
      · have hs := hstep (Fin.last e')
        have hsucc : (Fin.last e').succ = Fin.last (e' + 1) := Fin.ext (by simp)
        rw [hsucc, hvl, Matrix.mulVec_zero, zero_add] at hs
        exact hs

private lemma hasRightKerPoly_minimal_li {p q e : ℕ} {A B : Matrix (Fin p) (Fin q) ℂ}
    (v : Fin (e + 1) → Fin q → ℂ)
    (hne : ∃ j, v j ≠ 0)
    (h0 : A *ᵥ v 0 = 0)
    (hstep : ∀ i : Fin e, A *ᵥ v i.succ + B *ᵥ v i.castSucc = 0)
    (hlast : B *ᵥ v (Fin.last e) = 0)
    (hmin : ∀ e' < e, ¬ HasRightKerPoly A B e') :
    LinearIndependent ℂ (fun i : Fin e => B *ᵥ v i.castSucc) ∧ LinearIndependent ℂ v := by
  obtain ⟨hv0, hvl⟩ := hasRightKerPoly_minimal_endpoints v hne h0 hstep hlast hmin
  have hw_li : LinearIndependent ℂ (fun i : Fin e => B *ᵥ v i.castSucc) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne_c
    push Not at hne_c
    -- Pick the largest index `k < e` with `c k ≠ 0`.
    let S : Finset (Fin e) := Finset.univ.filter (fun i => c i ≠ 0)
    have hS : S.Nonempty := by
      rcases hne_c with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let k : Fin e := S.max' hS
    have hk_ne : c k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hk_max : ∀ i : Fin e, k.1 < i.1 → c i = 0 := by
      intro i hi
      by_contra hci
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
      have hle := Finset.le_max' S i hmem
      exact absurd hi (not_lt_of_ge hle)
    -- Construct a degree-`k` right kernel polynomial `u`.
    let u : Fin (k.1 + 1) → Fin q → ℂ := fun j =>
      ∑ r : Fin (j.1 + 1), c ⟨k.1 - j.1 + r.1, by omega⟩ • v ⟨r.1, by omega⟩
    apply hmin k.1 k.2
    refine ⟨u, ⟨0, ?_⟩, ?_, ?_, ?_⟩
    · have hu0 : u 0 = c k • v 0 := by
        change ∑ r : Fin (0 + 1), c ⟨k.1 - 0 + r.1, by omega⟩ • v ⟨r.1, by omega⟩ = c k • v 0
        rw [Fin.sum_univ_one]
        rfl
      rw [hu0]
      exact smul_ne_zero hk_ne hv0
    · have hu0 : u 0 = c k • v 0 := by
        change ∑ r : Fin (0 + 1), c ⟨k.1 - 0 + r.1, by omega⟩ • v ⟨r.1, by omega⟩ = c k • v 0
        rw [Fin.sum_univ_one]
        rfl
      rw [hu0, Matrix.mulVec_smul, h0, smul_zero]
    · intro j
      simp only [u, Matrix.mulVec_sum, Matrix.mulVec_smul]
      rw [Fin.sum_univ_succ]
      have hzero_term : c ⟨k.1 - j.succ.1 + 0, by omega⟩ • (A *ᵥ v ⟨0, by omega⟩) = 0 := by
        have : (⟨0, by omega⟩ : Fin (e + 1)) = 0 := Fin.ext rfl
        rw [this, h0, smul_zero]
      simp only [Fin.val_zero, hzero_term, zero_add]
      change (∑ r : Fin (j.1 + 1), c ⟨k.1 - (j.1 + 1) + (r.1 + 1), by omega⟩ • (A *ᵥ v ⟨r.1 + 1, by omega⟩)) +
          (∑ r : Fin (j.1 + 1), c ⟨k.1 - j.1 + r.1, by omega⟩ • (B *ᵥ v ⟨r.1, by omega⟩)) = 0
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hidx1 : (⟨k.1 - (j.1 + 1) + (r.1 + 1), by omega⟩ : Fin e) =
          ⟨k.1 - j.1 + r.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hstep_r := hstep ⟨r.1, by omega⟩
      have hv_succ : (⟨r.1 + 1, by omega⟩ : Fin (e + 1)) = (⟨r.1, by omega⟩ : Fin e).succ :=
        Fin.ext (by dsimp)
      have hv_cast : (⟨r.1, by omega⟩ : Fin (e + 1)) = (⟨r.1, by omega⟩ : Fin e).castSucc :=
        Fin.ext (by dsimp)
      rw [hidx1, hv_succ, hv_cast, ← smul_add, hstep_r, smul_zero]
    · simp only [u, Fin.val_last, Nat.sub_self, zero_add, Matrix.mulVec_sum, Matrix.mulVec_smul]
      have hsum_eq :
          (∑ r : Fin (k.1 + 1), c ⟨r.1, by omega⟩ • (B *ᵥ v ⟨r.1, by omega⟩)) =
          ∑ i : Fin e, c i • (B *ᵥ v i.castSucc) := by
        symm
        calc ∑ i : Fin e, c i • (B *ᵥ v i.castSucc)
            = ∑ i : Fin e, if hi : i.1 < k.1 + 1 then c ⟨i.1, by omega⟩ • (B *ᵥ v ⟨i.1, by omega⟩) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs with hi
              · rfl
              · rw [hk_max i (by omega), zero_smul]
          _ = ∑ r : Fin (k.1 + 1), c ⟨r.1, by omega⟩ • (B *ᵥ v ⟨r.1, by omega⟩) :=
              sum_fin_pad (by omega : k.1 + 1 ≤ e)
                (fun r : Fin (k.1 + 1) => c ⟨r.1, by omega⟩ • (B *ᵥ v ⟨r.1, by omega⟩))
      rw [hsum_eq, hc]
  refine ⟨hw_li, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hBc : ∑ i : Fin e, c i.castSucc • (B *ᵥ v i.castSucc) = 0 := by
    have h1 := congr_arg (B *ᵥ ·) hc
    rw [Matrix.mulVec_zero, Matrix.mulVec_sum, Fin.sum_univ_castSucc] at h1
    simp only [Matrix.mulVec_smul, hlast, smul_zero, add_zero] at h1
    exact h1
  have hc_init : ∀ i : Fin e, c i.castSucc = 0 :=
    (Fintype.linearIndependent_iff.mp hw_li) (fun i => c i.castSucc) hBc
  have hc_last : c (Fin.last e) = 0 := by
    rw [Fin.sum_univ_castSucc] at hc
    have hsum0 : ∑ i : Fin e, c i.castSucc • v i.castSucc = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hc_init i, zero_smul]
    rw [hsum0, zero_add] at hc
    exact (smul_eq_zero.mp hc).resolve_right hvl
  intro j
  refine Fin.lastCases hc_last hc_init j

/-- Extend a linearly independent `k`-tuple of vectors in `ℂ^m` to an invertible `m × m` matrix
whose first `k` columns are the given vectors. -/
private lemma exists_isUnit_matrix_extending {m k : ℕ} (v : Fin k → Fin m → ℂ)
    (hli : LinearIndependent ℂ v) :
    ∃ (hk : k ≤ m) (Q : Matrix (Fin m) (Fin m) ℂ),
      IsUnit Q ∧
      ∀ (j : Fin k) (i : Fin m), Q i ⟨j.1, by omega⟩ = v j i := by
  have hk : k ≤ m := by
    have h1 := hli.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using h1
  let W : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ (Set.range v)
  let bW : Module.Basis (Fin k) ℂ W := Module.Basis.span hli
  have hbW_val : ∀ j : Fin k, (bW j).1 = v j := fun j =>
    congr_arg Subtype.val (Module.Basis.span_apply hli j)
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  let m' := Module.finrank ℂ U
  have hdim : k + m' = m := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hWU
    have hW : Module.finrank ℂ W = k := by
      have := Module.finrank_eq_card_basis bW; simpa using this
    rw [hW, Module.finrank_fin_fun] at h1
    exact h1
  let bU : Module.Basis (Fin m') ℂ U := Module.finBasis ℂ U
  let bAll : Module.Basis (Fin k ⊕ Fin m') ℂ (Fin m → ℂ) :=
    (bW.prod bU).map (Submodule.prodEquivOfIsCompl W U hWU)
  let e : Fin k ⊕ Fin m' ≃ Fin m := finSumFinEquiv.trans (finCongr hdim)
  let b : Module.Basis (Fin m) ℂ (Fin m → ℂ) := bAll.reindex e
  let Q : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => b j i
  have hQ : IsUnit Q := by
    have h1 : Q = (Pi.basisFun ℂ (Fin m)).toMatrix b := by
      ext i j; simp [Q, Matrix.of_apply, Module.Basis.toMatrix_apply]
    refine ⟨⟨Q, b.toMatrix (Pi.basisFun ℂ (Fin m)), ?_, ?_⟩, rfl⟩
    · rw [h1, Module.Basis.toMatrix_mul_toMatrix_flip]
    · rw [h1, Module.Basis.toMatrix_mul_toMatrix_flip]
  refine ⟨hk, Q, hQ, fun j i => ?_⟩
  have hej : e (Sum.inl j) = ⟨j.1, by omega⟩ := by
    ext; simp [e, finSumFinEquiv, Fin.addCases]
  have hbj : b ⟨j.1, by omega⟩ = v j := by
    rw [← hej]
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, bAll,
      Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply]
    change ((bW j).1 + (0 : U).1) = v j
    simp [hbW_val j]
  simp [Q, hbj]

/-- Block upper-triangularization of `(A, B)` around a minimal-degree right kernel polynomial. -/
private lemma kron_split_upper_tri {p q e : ℕ} {A B : Matrix (Fin p) (Fin q) ℂ}
    (hk : HasRightKerPoly A B e) (hmin : ∀ e' < e, ¬ HasRightKerPoly A B e') :
    ∃ (hp : e ≤ p) (hq : e + 1 ≤ q)
      (CA CB : Matrix (Fin e) (Fin (q - (e + 1))) ℂ)
      (A₂ B₂ : Matrix (Fin (p - e)) (Fin (q - (e + 1))) ℂ),
      PencilEquiv A B
        ((Matrix.fromBlocks (kronA e) CA 0 A₂).reindex
          (finSumFinEquiv.trans (finCongr (by omega)))
          (finSumFinEquiv.trans (finCongr (by omega))))
        ((Matrix.fromBlocks (kronB e) CB 0 B₂).reindex
          (finSumFinEquiv.trans (finCongr (by omega)))
          (finSumFinEquiv.trans (finCongr (by omega)))) := by
  rcases hk with ⟨v, hne, h0, hstep, hlast⟩
  obtain ⟨hw_li, hv_li⟩ := hasRightKerPoly_minimal_li v hne h0 hstep hlast hmin
  obtain ⟨hp, P0, hP0, hP0_col⟩ := exists_isUnit_matrix_extending (fun i : Fin e => B *ᵥ v i.castSucc) hw_li
  obtain ⟨hq, Q, hQ, hQ_col⟩ := exists_isUnit_matrix_extending v hv_li
  rcases hP0 with ⟨uP, huP⟩
  let P : Matrix (Fin p) (Fin p) ℂ := ↑uP⁻¹
  have hP : IsUnit P := Units.isUnit uP⁻¹
  have hPP0 : P * P0 = 1 := by rw [← huP]; exact Units.inv_mul uP
  let eP : Fin e ⊕ Fin (p - e) ≃ Fin p := finSumFinEquiv.trans (finCongr (by omega))
  let eQ : Fin (e + 1) ⊕ Fin (q - (e + 1)) ≃ Fin q := finSumFinEquiv.trans (finCongr (by omega))
  let MA : Matrix (Fin e ⊕ Fin (p - e)) (Fin (e + 1) ⊕ Fin (q - (e + 1))) ℂ :=
    (P * A * Q).reindex eP.symm eQ.symm
  let MB : Matrix (Fin e ⊕ Fin (p - e)) (Fin (e + 1) ⊕ Fin (q - (e + 1))) ℂ :=
    (P * B * Q).reindex eP.symm eQ.symm
  let CA : Matrix (Fin e) (Fin (q - (e + 1))) ℂ := Matrix.toBlocks₁₂ MA
  let CB : Matrix (Fin e) (Fin (q - (e + 1))) ℂ := Matrix.toBlocks₁₂ MB
  let A₂ : Matrix (Fin (p - e)) (Fin (q - (e + 1))) ℂ := Matrix.toBlocks₂₂ MA
  let B₂ : Matrix (Fin (p - e)) (Fin (q - (e + 1))) ℂ := Matrix.toBlocks₂₂ MB
  have hP_mul_w : ∀ r : Fin e, P *ᵥ (B *ᵥ v r.castSucc) = Pi.single ⟨r.1, by omega⟩ 1 := by
    intro r
    have hw_eq : (B *ᵥ v r.castSucc) = P0 *ᵥ Pi.single ⟨r.1, by omega⟩ 1 := by
      ext i
      simp only [Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul,
        Matrix.col_apply, one_mul]
      exact (hP0_col r i).symm
    rw [hw_eq, Matrix.mulVec_mulVec, hPP0, Matrix.one_mulVec]
  have hQ_mul_e : ∀ j : Fin (e + 1), Q *ᵥ Pi.single ⟨j.1, by omega⟩ 1 = v j := by
    intro j
    ext i
    simp only [Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul,
      Matrix.col_apply, one_mul]
    exact hQ_col j i
  have hMA_col : ∀ j : Fin (e + 1), ∀ i : Fin p,
      (P * A * Q) i ⟨j.1, by omega⟩ =
        if hi : i.1 < e then kronA e ⟨i.1, hi⟩ j else 0 := by
    intro j i
    have h1 : (P * A * Q) i ⟨j.1, by omega⟩ = ((P * A * Q) *ᵥ Pi.single ⟨j.1, by omega⟩ 1) i := by
      simp [Matrix.mulVec_single]
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ_mul_e j]
    refine Fin.cases ?_ ?_ j
    · rw [h0, Matrix.mulVec_zero, Pi.zero_apply]
      split_ifs with hi
      · simp [kronA]
      · rfl
    · intro r
      have hAr : A *ᵥ v r.succ = -(B *ᵥ v r.castSucc) := eq_neg_of_add_eq_zero_left (hstep r)
      rw [hAr, Matrix.mulVec_neg, hP_mul_w r, Pi.neg_apply, Pi.single_apply]
      by_cases hi : i.1 < e
      · rw [dite_eq_left hi]
        by_cases h_eq : i = ⟨r.1, by omega⟩
        · simp [h_eq, kronA]
        · have hval : r.1 ≠ i.1 := fun h => h_eq (Fin.ext h.symm)
          simp [h_eq, kronA, hval]
      · rw [dite_eq_right hi]
        have h_ne : i ≠ ⟨r.1, by omega⟩ := fun h => by
          have := congr_arg Fin.val h; dsimp at this; omega
        simp [h_ne]
  have hMB_col : ∀ j : Fin (e + 1), ∀ i : Fin p,
      (P * B * Q) i ⟨j.1, by omega⟩ =
        if hi : i.1 < e then kronB e ⟨i.1, hi⟩ j else 0 := by
    intro j i
    have h1 : (P * B * Q) i ⟨j.1, by omega⟩ = ((P * B * Q) *ᵥ Pi.single ⟨j.1, by omega⟩ 1) i := by
      simp [Matrix.mulVec_single]
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ_mul_e j]
    refine Fin.lastCases ?_ ?_ j
    · rw [hlast, Matrix.mulVec_zero, Pi.zero_apply]
      split_ifs with hi
      · have : e ≠ i.1 := by omega
        simp [kronB, this]
      · rfl
    · intro r
      rw [hP_mul_w r, Pi.single_apply]
      by_cases hi : i.1 < e
      · rw [dite_eq_left hi]
        by_cases h_eq : i = ⟨r.1, by omega⟩
        · simp [h_eq, kronB]
        · have hval : r.1 ≠ i.1 := fun h => h_eq (Fin.ext h.symm)
          simp [h_eq, kronB, hval]
      · rw [dite_eq_right hi]
        have h_ne : i ≠ ⟨r.1, by omega⟩ := fun h => by
          have := congr_arg Fin.val h; dsimp at this; omega
        simp [h_ne]
  refine ⟨hp, hq, CA, CB, A₂, B₂, P, Q, hP, hQ, ?_, ?_⟩
  · ext i j
    have heP : eP (eP.symm i) = i := eP.apply_symm_apply i
    have heQ : eQ (eQ.symm j) = j := eQ.apply_symm_apply j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases hi : eP.symm i with i₁ | i₂ <;> rcases hj : eQ.symm j with j₁ | j₂
    · simp only [Matrix.fromBlocks_apply₁₁]
      have hi_eq : i = ⟨i₁.1, by omega⟩ := by
        rw [← heP, hi]; ext; simp [eP, finSumFinEquiv, Fin.addCases]
      have hj_eq : j = ⟨j₁.1, by omega⟩ := by
        rw [← heQ, hj]; ext; simp [eQ, finSumFinEquiv, Fin.addCases]
      rw [hi_eq, hj_eq, hMA_col j₁ ⟨i₁.1, by omega⟩]
      simp [i₁.2]
    · simp only [Matrix.fromBlocks_apply₁₂, CA, Matrix.toBlocks₁₂, MA, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm]
      rw [← hi, ← hj, heP, heQ]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hi_ge : ¬ i.1 < e := by
        rw [← heP, hi]
        simp only [eP, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd]
        omega
      have hj_eq : j = ⟨j₁.1, by omega⟩ := by
        rw [← heQ, hj]; ext; simp [eQ, finSumFinEquiv, Fin.addCases]
      rw [hj_eq, hMA_col j₁ i, dite_eq_right hi_ge]
    · simp only [Matrix.fromBlocks_apply₂₂, A₂, Matrix.toBlocks₂₂, MA, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm]
      rw [← hi, ← hj, heP, heQ]
  · ext i j
    have heP : eP (eP.symm i) = i := eP.apply_symm_apply i
    have heQ : eQ (eQ.symm j) = j := eQ.apply_symm_apply j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases hi : eP.symm i with i₁ | i₂ <;> rcases hj : eQ.symm j with j₁ | j₂
    · simp only [Matrix.fromBlocks_apply₁₁]
      have hi_eq : i = ⟨i₁.1, by omega⟩ := by
        rw [← heP, hi]; ext; simp [eP, finSumFinEquiv, Fin.addCases]
      have hj_eq : j = ⟨j₁.1, by omega⟩ := by
        rw [← heQ, hj]; ext; simp [eQ, finSumFinEquiv, Fin.addCases]
      rw [hi_eq, hj_eq, hMB_col j₁ ⟨i₁.1, by omega⟩]
      simp [i₁.2]
    · simp only [Matrix.fromBlocks_apply₁₂, CB, Matrix.toBlocks₁₂, MB, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm]
      rw [← hi, ← hj, heP, heQ]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hi_ge : ¬ i.1 < e := by
        rw [← heP, hi]
        simp only [eP, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd]
        omega
      have hj_eq : j = ⟨j₁.1, by omega⟩ := by
        rw [← heQ, hj]; ext; simp [eQ, finSumFinEquiv, Fin.addCases]
      rw [hj_eq, hMB_col j₁ i, dite_eq_right hi_ge]
    · simp only [Matrix.fromBlocks_apply₂₂, B₂, Matrix.toBlocks₂₂, MB, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm]
      rw [← hi, ← hj, heP, heQ]

/-- Closed-form diagonal telescoping lift solving `(A_e + t B_e) w(t) = p(t)` with `deg w ≤ e - 1`
for any polynomial vector `p(t)` of degree `≤ e - 1`. -/
private def liftW {e : ℕ} (p : Fin e → Fin e → ℂ) (r : Fin e) (k : Fin (e + 1)) : ℂ :=
  if h : r.1 < k.1 then
    - ∑ s : Fin (r.1 + 1), p ⟨s.1, by omega⟩ ⟨k.1 - 1 - r.1 + s.1, by omega⟩
  else
    ∑ s : Fin (e - 1 - r.1), p ⟨r.1 + 1 + s.1, by omega⟩ ⟨k.1 + s.1, by omega⟩

private lemma kronA_mulVec_apply {e : ℕ} (w : Fin (e + 1) → ℂ) (i : Fin e) :
    (kronA e *ᵥ w) i = - w i.succ := by
  simp only [Matrix.mulVec, dotProduct, kronA, Matrix.of_apply]
  rw [Finset.sum_eq_single i.succ]
  · simp
  · intro k _ hk
    have : k.1 ≠ i.1 + 1 := fun h => hk (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma kronB_mulVec_apply {e : ℕ} (w : Fin (e + 1) → ℂ) (i : Fin e) :
    (kronB e *ᵥ w) i = w i.castSucc := by
  simp only [Matrix.mulVec, dotProduct, kronB, Matrix.of_apply]
  rw [Finset.sum_eq_single i.castSucc]
  · simp
  · intro k _ hk
    have : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma liftW_zero {e : ℕ} (he : 1 ≤ e) (p : Fin e → Fin e → ℂ) :
    kronA e *ᵥ liftW p ⟨0, by omega⟩ = p ⟨0, by omega⟩ := by
  ext i
  rw [kronA_mulVec_apply]
  have hlt : (0 : ℕ) < i.1 + 1 := by omega
  simp only [liftW, Fin.val_succ, hlt, ↓reduceDIte, neg_neg]
  rw [Fin.sum_univ_one]
  simp

private lemma liftW_step {e : ℕ} (p : Fin e → Fin e → ℂ) (r : Fin (e - 1)) :
    kronA e *ᵥ liftW p ⟨r.1 + 1, by omega⟩ + kronB e *ᵥ liftW p ⟨r.1, by omega⟩ =
      p ⟨r.1 + 1, by omega⟩ := by
  ext i
  rw [Pi.add_apply, kronA_mulVec_apply, kronB_mulVec_apply]
  by_cases hri : r.1 < i.1
  · have h1 : (⟨r.1 + 1, by omega⟩ : Fin e).1 < i.succ.1 := by dsimp; omega
    have h2 : (⟨r.1, by omega⟩ : Fin e).1 < i.castSucc.1 := by dsimp; omega
    simp only [liftW, h1, h2, ↓reduceDIte, neg_neg]
    rw [Fin.sum_univ_castSucc]
    have htail :
        (∑ s : Fin (r.1 + 1), p ⟨s.castSucc.1, by omega⟩ ⟨i.succ.1 - 1 - (r.1 + 1) + s.castSucc.1, by omega⟩) =
        ∑ s : Fin (r.1 + 1), p ⟨s.1, by omega⟩ ⟨i.castSucc.1 - 1 - r.1 + s.1, by omega⟩ := by
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1; ext; dsimp; omega
    rw [htail]
    have hlast_eq :
        p ⟨(Fin.last (r.1 + 1)).1, by omega⟩
          ⟨i.succ.1 - 1 - (r.1 + 1) + (Fin.last (r.1 + 1)).1, by omega⟩ =
        p ⟨r.1 + 1, by omega⟩ i := by
      congr 1
      ext; dsimp; omega
    rw [hlast_eq]
    ring
  · have h1 : ¬ (⟨r.1 + 1, by omega⟩ : Fin e).1 < i.succ.1 := by dsimp; omega
    have h2 : ¬ (⟨r.1, by omega⟩ : Fin e).1 < i.castSucc.1 := by dsimp; omega
    have hir : i.1 ≤ r.1 := by omega
    simp only [liftW, h1, h2, ↓reduceDIte]
    have hlen : e - 1 - r.1 = (e - 1 - (r.1 + 1)) + 1 := by omega
    have hsplit :
        (∑ s : Fin (e - 1 - r.1), p ⟨r.1 + 1 + s.1, by omega⟩ ⟨i.castSucc.1 + s.1, by simp; omega⟩) =
        p ⟨r.1 + 1, by omega⟩ i +
        ∑ s : Fin (e - 1 - (r.1 + 1)),
          p ⟨r.1 + 1 + 1 + s.1, by omega⟩ ⟨i.succ.1 + s.1, by simp; omega⟩ := by
      let f : Fin ((e - 1 - (r.1 + 1)) + 1) → ℂ := fun s =>
        p ⟨r.1 + 1 + s.1, by omega⟩ ⟨i.1 + s.1, by have := i.2; have := r.2; have := s.2; omega⟩
      have hre : (∑ s : Fin (e - 1 - r.1), p ⟨r.1 + 1 + s.1, by omega⟩ ⟨i.castSucc.1 + s.1, by simp; omega⟩) =
          ∑ s : Fin ((e - 1 - (r.1 + 1)) + 1), f s :=
        Fintype.sum_equiv (finCongr hlen) _ _ fun s => by simp [f]
      rw [hre, Fin.sum_univ_succ]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => ?_
        simp only [f]
        congr 1
        · ext; dsimp; omega
        · ext; dsimp; omega
    rw [hsplit]
    ring

private lemma liftW_last {e : ℕ} (he : 1 ≤ e) (p : Fin e → Fin e → ℂ) :
    kronB e *ᵥ liftW p ⟨e - 1, by omega⟩ = 0 := by
  ext i
  rw [kronB_mulVec_apply, Pi.zero_apply]
  have hnot : ¬ (⟨e - 1, by omega⟩ : Fin e).1 < i.castSucc.1 := by dsimp; omega
  simp only [liftW, hnot, ↓reduceDIte]
  exact Finset.sum_eq_zero fun s _ => by have := s.2; omega

/-- Finite-dimensional surjectivity criterion: a linear map whose range is annihilated only by
the zero functional is surjective. -/
private lemma linearMap_surjective_of_dual_eq_zero {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F]
    (Φ : E →ₗ[ℂ] F)
    (hdual : ∀ ψ : F →ₗ[ℂ] ℂ, (∀ x, ψ (Φ x) = 0) → ψ = 0) :
    Function.Surjective Φ := by
  intro y
  by_contra hy
  let S : Submodule ℂ F := LinearMap.range Φ
  have hyS : y ∉ S := fun ⟨x, hx⟩ => hy ⟨x, hx⟩
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  have hTne : T ≠ ⊥ := by
    intro hT
    have hStop : S = ⊤ := by
      have := hST.sup_eq_top; rw [hT, sup_bot_eq] at this; exact this
    exact hyS (hStop.symm ▸ Submodule.mem_top)
  have hTpos : 0 < Module.finrank ℂ T := by
    by_contra h0
    push Not at h0
    exact hTne ((Submodule.finrank_eq_zero).mp (Nat.le_zero.mp h0))
  let bT : Module.Basis (Fin (Module.finrank ℂ T)) ℂ T := Module.finBasis ℂ T
  let projT : F →ₗ[ℂ] T :=
    (LinearMap.snd ℂ S T).comp (Submodule.prodEquivOfIsCompl S T hST).symm.toLinearMap
  let i0 : Fin (Module.finrank ℂ T) := ⟨0, hTpos⟩
  let ψ : F →ₗ[ℂ] ℂ := (bT.coord i0).comp projT
  have hψ0 : ψ = 0 := by
    apply hdual ψ
    intro x
    have hxS : Φ x ∈ S := ⟨x, rfl⟩
    have hproj : projT (Φ x) = 0 := by
      have h1 : (Submodule.prodEquivOfIsCompl S T hST) (⟨Φ x, hxS⟩, 0) = Φ x := by
        change (⟨Φ x, hxS⟩ : S).1 + (0 : T).1 = Φ x
        simp
      have h2 := congr_arg (Submodule.prodEquivOfIsCompl S T hST).symm h1
      rw [LinearEquiv.symm_apply_apply] at h2
      simp only [projT, LinearMap.comp_apply, LinearEquiv.coe_coe, ← h2, LinearMap.snd_apply]
    simp [ψ, hproj]
  have hψne : ψ (bT i0).1 = 1 := by
    have h1 : (Submodule.prodEquivOfIsCompl S T hST) (0, bT i0) = (bT i0).1 := by
      change (0 : S).1 + (bT i0).1 = (bT i0).1
      simp
    have h2 := congr_arg (Submodule.prodEquivOfIsCompl S T hST).symm h1
    rw [LinearEquiv.symm_apply_apply] at h2
    simp only [ψ, projT, LinearMap.comp_apply, LinearEquiv.coe_coe, ← h2, LinearMap.snd_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [hψ0, LinearMap.zero_apply] at hψne
  exact zero_ne_one hψne

/-- Elimination of the off-diagonal coupling `(CA, CB)` in the block upper-triangular form
when `e` is minimal for the full pencil. -/
private lemma kron_eliminate_top_right {e p' q' : ℕ}
    (CA CB : Matrix (Fin e) (Fin q') ℂ)
    (A₂ B₂ : Matrix (Fin p') (Fin q') ℂ)
    (hmin : ∀ e' < e, ¬ HasRightKerPoly
      ((Matrix.fromBlocks (kronA e) CA 0 A₂).reindex finSumFinEquiv finSumFinEquiv)
      ((Matrix.fromBlocks (kronB e) CB 0 B₂).reindex finSumFinEquiv finSumFinEquiv) e') :
    ∃ (X : Matrix (Fin (e + 1)) (Fin q') ℂ) (Y : Matrix (Fin e) (Fin p') ℂ),
      kronA e * X + Y * A₂ = -CA ∧ kronB e * X + Y * B₂ = -CB := by
  let Φ : (Matrix (Fin (e + 1)) (Fin q') ℂ × Matrix (Fin e) (Fin p') ℂ) →ₗ[ℂ]
      (Matrix (Fin e) (Fin q') ℂ × Matrix (Fin e) (Fin q') ℂ) :=
    { toFun := fun xy => (kronA e * xy.1 + xy.2 * A₂, kronB e * xy.1 + xy.2 * B₂)
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by
        refine Prod.ext ?_ ?_ <;> (simp [Matrix.mul_add, Matrix.add_mul]; abel)
      map_smul' := fun c ⟨x, y⟩ => by
        refine Prod.ext ?_ ?_ <;> simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hsurj : Function.Surjective Φ := by
    apply linearMap_surjective_of_dual_eq_zero Φ
    intro ψ hψ
    -- Represent `ψ(M, N) = ∑ i j, U j i * M i j + ∑ i j, V j i * N i j`.
    let U : Matrix (Fin q') (Fin e) ℂ :=
      fun j i => ψ (Matrix.single i j (1 : ℂ), 0)
    let V : Matrix (Fin q') (Fin e) ℂ :=
      fun j i => ψ (0, Matrix.single i j (1 : ℂ))
    have hψ_repr : ∀ (M N : Matrix (Fin e) (Fin q') ℂ),
        ψ (M, N) = ∑ i : Fin e, ∑ j : Fin q', (U j i * M i j + V j i * N i j) := by
      intro M N
      have hM : M = ∑ i : Fin e, ∑ j : Fin q', M i j • Matrix.single i j (1 : ℂ) := by
        ext r c
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => by simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hN : N = ∑ i : Fin e, ∑ j : Fin q', N i j • Matrix.single i j (1 : ℂ) := by
        ext r c
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => by simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpair : (M, N) =
          ∑ i : Fin e, ∑ j : Fin q',
            (M i j • (Matrix.single i j (1 : ℂ), (0 : Matrix (Fin e) (Fin q') ℂ)) +
             N i j • ((0 : Matrix (Fin e) (Fin q') ℂ), Matrix.single i j (1 : ℂ))) := by
        ext r c
        · simp only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
          exact congr_fun (congr_fun hM r) c
        · simp only [Prod.snd_sum, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
          exact congr_fun (congr_fun hN r) c
      rw [hpair, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_add, map_smul, smul_eq_mul, U, V]
      ring
    -- Dual equation 1: `U * kronA e + V * kronB e = 0`.
    have hUV1 : U * kronA e + V * kronB e = 0 := by
      ext j k
      have h1 := hψ (Matrix.single k j (1 : ℂ), 0)
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.zero_mul, add_zero] at h1
      rw [hψ_repr] at h1
      have hsum : (∑ i : Fin e, ∑ j' : Fin q',
          (U j' i * (kronA e * Matrix.single k j (1 : ℂ)) i j' +
           V j' i * (kronB e * Matrix.single k j (1 : ℂ)) i j')) =
          (U * kronA e + V * kronB e) j k := by
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
        have hinner : ∀ i : Fin e,
            (∑ j' : Fin q',
              (U j' i * ∑ l : Fin (e + 1), kronA e i l * (if k = l ∧ j = j' then (1 : ℂ) else 0) +
               V j' i * ∑ l : Fin (e + 1), kronB e i l * (if k = l ∧ j = j' then (1 : ℂ) else 0))) =
            U j i * kronA e i k + V j i * kronB e i k := by
          intro i
          rw [Finset.sum_eq_single j]
          · simp only [and_true]
            congr 1
            · rw [Finset.sum_eq_single k]
              · simp
              · intro l _ hl; have : k ≠ l := hl.symm; simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_single k]
              · simp
              · intro l _ hl; have : k ≠ l := hl.symm; simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
          · intro j' _ hj'
            have : j ≠ j' := hj'.symm
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, Finset.sum_add_distrib]
      rw [← hsum, h1, Matrix.zero_apply]
    -- Dual equation 2: `A₂ * U + B₂ * V = 0`.
    have hUV2 : A₂ * U + B₂ * V = 0 := by
      ext r i
      have h1 := hψ (0, Matrix.single i r (1 : ℂ))
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_zero, zero_add] at h1
      rw [hψ_repr] at h1
      have hsum : (∑ i' : Fin e, ∑ j : Fin q',
          (U j i' * (Matrix.single i r (1 : ℂ) * A₂) i' j +
           V j i' * (Matrix.single i r (1 : ℂ) * B₂) i' j)) =
          (A₂ * U + B₂ * V) r i := by
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single i]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hA : (∑ l : Fin p', (if i = i ∧ r = l then (1 : ℂ) else 0) * A₂ l j) = A₂ r j := by
            rw [Finset.sum_eq_single r]
            · simp
            · intro l _ hl; have : r ≠ l := hl.symm; simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hB : (∑ l : Fin p', (if i = i ∧ r = l then (1 : ℂ) else 0) * B₂ l j) = B₂ r j := by
            rw [Finset.sum_eq_single r]
            · simp
            · intro l _ hl; have : r ≠ l := hl.symm; simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hA, hB]; ring
        · intro i' _ hi'
          have : i ≠ i' := hi'.symm
          refine Finset.sum_eq_zero fun j _ => by simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hsum, h1, Matrix.zero_apply]
    -- Deduce `U = 0` and `V = 0`.
    have hUV_zero : U = 0 ∧ V = 0 := by
      cases e with
      | zero =>
        exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      | succ e' =>
        -- Column relations from `U * kronA (e' + 1) + V * kronB (e' + 1) = 0`:
        -- `V j 0 = 0`, `V j i.succ = U j i.castSucc`, `U j (Fin.last e') = 0`.
        have hV0 : ∀ j : Fin q', V j 0 = 0 := by
          intro j
          have h0 := congr_fun (congr_fun hUV1 j) 0
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, kronA, kronB,
            Matrix.of_apply, Fin.val_zero] at h0
          have hA0 : ∑ i : Fin (e' + 1), U j i * (if 0 = i.1 + 1 then (-1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp
          have hB0 : ∑ i : Fin (e' + 1), V j i * (if 0 = i.1 then (1 : ℂ) else 0) = V j 0 := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro i _ hi
              have : 0 ≠ i.1 := fun h => hi (Fin.ext h.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h0' : (∑ i : Fin (e' + 1), U j i * (if 0 = i.1 + 1 then (-1 : ℂ) else 0)) +
              (∑ i : Fin (e' + 1), V j i * (if 0 = i.1 then (1 : ℂ) else 0)) = 0 := h0
          rw [hA0, hB0, zero_add] at h0'
          exact h0'
        have hVU : ∀ (j : Fin q') (i : Fin e'), V j i.succ = U j i.castSucc := by
          intro j i
          have hk := congr_fun (congr_fun hUV1 j) i.succ.castSucc
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, kronA, kronB,
            Matrix.of_apply, Fin.val_castSucc, Fin.val_succ] at hk
          have hAk : ∑ l : Fin (e' + 1), U j l * (if i.1 + 1 = l.1 + 1 then (-1 : ℂ) else 0) =
              - U j i.castSucc := by
            rw [Finset.sum_eq_single i.castSucc]
            · simp
            · intro l _ hl
              have : i.1 ≠ l.1 := fun h => hl (Fin.ext h.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hBk : ∑ l : Fin (e' + 1), V j l * (if i.1 + 1 = l.1 then (1 : ℂ) else 0) =
              V j i.succ := by
            rw [Finset.sum_eq_single i.succ]
            · simp
            · intro l _ hl
              have : i.1 + 1 ≠ l.1 := fun h => hl (Fin.ext h.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hAk, hBk] at hk
          exact eq_of_sub_eq_zero (by linear_combination hk)
        have hUlast : ∀ j : Fin q', U j (Fin.last e') = 0 := by
          intro j
          have hl := congr_fun (congr_fun hUV1 j) (Fin.last (e' + 1))
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, kronA, kronB,
            Matrix.of_apply, Fin.val_last] at hl
          have hAl : ∑ l : Fin (e' + 1), U j l * (if e' + 1 = l.1 + 1 then (-1 : ℂ) else 0) =
              - U j (Fin.last e') := by
            rw [Finset.sum_eq_single (Fin.last e')]
            · simp
            · intro l _ hne
              have : e' ≠ l.1 := fun h => hne (Fin.ext h.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hBl : ∑ l : Fin (e' + 1), V j l * (if e' + 1 = l.1 then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun l _ => by
              have : e' + 1 ≠ l.1 := by omega
              simp [this]
          rw [hAl, hBl, add_zero, neg_eq_zero] at hl
          exact hl
        -- If `U = 0`, then `V = 0` immediately from `hV0` and `hVU`.
        suffices hU0 : U = 0 by
          refine ⟨hU0, ?_⟩
          ext j i
          refine Fin.cases (hV0 j) (fun k => ?_) i
          rw [hVU j k, hU0]
          rfl
        -- Suppose for contradiction `U ≠ 0`. Then `e' ≥ 1` and we lift `U` to a degree-`e'`
        -- right kernel polynomial of the full upper-triangular pencil, contradicting `hmin`.
        by_contra hUne
        have hexU : ∃ r : Fin (e' + 1), (fun j => U j r) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hUne
          ext j r
          exact congr_fun (hall r) j
        -- Define `u r j = U j r` and `p r i = -(CA *ᵥ u r + CB *ᵥ v r) i`.
        let uvec : Fin (e' + 1) → Fin q' → ℂ := fun r j => U j r
        let vvec : Fin (e' + 1) → Fin q' → ℂ := fun r j => V j r
        let pvec : Fin (e' + 1) → Fin (e' + 1) → ℂ := fun r =>
          -(CA *ᵥ uvec r + CB *ᵥ vvec r)
        let z : Fin (e' + 1) → Fin ((e' + 1 + 1) + q') → ℂ := fun r idx =>
          match finSumFinEquiv.symm idx with
          | Sum.inl k => liftW pvec r k
          | Sum.inr j => uvec r j
        -- Verify `z` is a degree-`e'` right kernel polynomial of the block upper-triangular pencil!
        apply hmin e' (Nat.lt_succ_self e')
        refine ⟨z, ?_, ?_, ?_, ?_⟩
        · rcases hexU with ⟨r, hr⟩
          refine ⟨r, fun hz => hr ?_⟩
          ext j
          have := congr_fun hz (finSumFinEquiv (Sum.inr j))
          simpa [z] using this
        · ext row
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
            Pi.zero_apply]
          rw [Fintype.sum_equiv finSumFinEquiv.symm
            (fun idx => Matrix.fromBlocks (kronA (e' + 1)) CA 0 A₂
              (finSumFinEquiv.symm row) (finSumFinEquiv.symm idx) * z 0 idx)
            (fun s => Matrix.fromBlocks (kronA (e' + 1)) CA 0 A₂
              (finSumFinEquiv.symm row) s * z 0 (finSumFinEquiv s))
            (fun idx => by simp)]
          rw [Fintype.sum_sum_type]
          rcases hrow : finSumFinEquiv.symm row with i | i
          · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, z,
              Equiv.symm_apply_apply]
            have h1 : (∑ k : Fin (e' + 1 + 1), kronA (e' + 1) i k * liftW pvec 0 k) =
                (kronA (e' + 1) *ᵥ liftW pvec 0) i := rfl
            have h2 : (∑ j : Fin q', CA i j * uvec 0 j) = (CA *ᵥ uvec 0) i := rfl
            have h0w : (kronA (e' + 1) *ᵥ liftW pvec 0) i = pvec 0 i := by
              have h := congr_fun (liftW_zero (by omega : 1 ≤ e' + 1) pvec) i
              exact h
            rw [h1, h2, h0w]
            have hv0' : vvec 0 = 0 := funext hV0
            simp [pvec, hv0']
          · simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              zero_mul, Finset.sum_const_zero, zero_add, z, Equiv.symm_apply_apply]
            have h2 := congr_fun (congr_fun hUV2 i) 0
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply] at h2
            have hB0 : ∑ j : Fin q', B₂ i j * V j 0 = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [hV0 j, mul_zero]
            rw [hB0, add_zero] at h2
            exact h2
        · intro r
          ext row
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
            Matrix.submatrix_apply, Pi.zero_apply]
          rw [Fintype.sum_equiv finSumFinEquiv.symm
            (fun idx => Matrix.fromBlocks (kronA (e' + 1)) CA 0 A₂
              (finSumFinEquiv.symm row) (finSumFinEquiv.symm idx) * z r.succ idx)
            (fun s => Matrix.fromBlocks (kronA (e' + 1)) CA 0 A₂
              (finSumFinEquiv.symm row) s * z r.succ (finSumFinEquiv s))
            (fun idx => by simp)]
          rw [Fintype.sum_equiv finSumFinEquiv.symm
            (fun idx => Matrix.fromBlocks (kronB (e' + 1)) CB 0 B₂
              (finSumFinEquiv.symm row) (finSumFinEquiv.symm idx) * z r.castSucc idx)
            (fun s => Matrix.fromBlocks (kronB (e' + 1)) CB 0 B₂
              (finSumFinEquiv.symm row) s * z r.castSucc (finSumFinEquiv s))
            (fun idx => by simp)]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          rcases hrow : finSumFinEquiv.symm row with i | i
          · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, z,
              Equiv.symm_apply_apply]
            have hA1 : (∑ k : Fin (e' + 1 + 1), kronA (e' + 1) i k * liftW pvec r.succ k) =
                (kronA (e' + 1) *ᵥ liftW pvec r.succ) i := rfl
            have hB1 : (∑ k : Fin (e' + 1 + 1), kronB (e' + 1) i k * liftW pvec r.castSucc k) =
                (kronB (e' + 1) *ᵥ liftW pvec r.castSucc) i := rfl
            have hCA : (∑ j : Fin q', CA i j * uvec r.succ j) = (CA *ᵥ uvec r.succ) i := rfl
            have hCB : (∑ j : Fin q', CB i j * uvec r.castSucc j) = (CB *ᵥ uvec r.castSucc) i := rfl
            have hstep_w : (kronA (e' + 1) *ᵥ liftW pvec r.succ) i +
                (kronB (e' + 1) *ᵥ liftW pvec r.castSucc) i = pvec r.succ i := by
              have h := congr_fun (liftW_step pvec ⟨r.1, by omega⟩) i
              have hr1 : (⟨r.1 + 1, by omega⟩ : Fin (e' + 1)) = r.succ := Fin.ext rfl
              have hr0 : (⟨r.1, by omega⟩ : Fin (e' + 1)) = r.castSucc := Fin.ext rfl
              rw [hr1, hr0] at h
              exact h
            have hvu : uvec r.castSucc = vvec r.succ := funext fun j => (hVU j r).symm
            rw [hA1, hB1, hCA, hCB]
            calc ((kronA (e' + 1) *ᵥ liftW pvec r.succ) i + (CA *ᵥ uvec r.succ) i) +
                  ((kronB (e' + 1) *ᵥ liftW pvec r.castSucc) i + (CB *ᵥ uvec r.castSucc) i)
                = ((kronA (e' + 1) *ᵥ liftW pvec r.succ) i +
                    (kronB (e' + 1) *ᵥ liftW pvec r.castSucc) i) +
                  ((CA *ᵥ uvec r.succ) i + (CB *ᵥ vvec r.succ) i) := by rw [hvu]; ring
              _ = pvec r.succ i + ((CA *ᵥ uvec r.succ) i + (CB *ᵥ vvec r.succ) i) := by
                  rw [hstep_w]
              _ = 0 := by simp [pvec]
          · simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              zero_mul, Finset.sum_const_zero, zero_add, z, Equiv.symm_apply_apply]
            have h2 := congr_fun (congr_fun hUV2 i) r.succ
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply] at h2
            have hvu : ∀ j : Fin q', uvec r.castSucc j = V j r.succ := fun j => (hVU j r).symm
            simp_rw [hvu]
            exact h2
        · ext row
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
            Pi.zero_apply]
          rw [Fintype.sum_equiv finSumFinEquiv.symm
            (fun idx => Matrix.fromBlocks (kronB (e' + 1)) CB 0 B₂
              (finSumFinEquiv.symm row) (finSumFinEquiv.symm idx) * z (Fin.last e') idx)
            (fun s => Matrix.fromBlocks (kronB (e' + 1)) CB 0 B₂
              (finSumFinEquiv.symm row) s * z (Fin.last e') (finSumFinEquiv s))
            (fun idx => by simp)]
          rw [Fintype.sum_sum_type]
          rcases hrow : finSumFinEquiv.symm row with i | i
          · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, z,
              Equiv.symm_apply_apply]
            have h1 : (∑ k : Fin (e' + 1 + 1), kronB (e' + 1) i k * liftW pvec (Fin.last e') k) =
                (kronB (e' + 1) *ᵥ liftW pvec (Fin.last e')) i := rfl
            have h2 : ∑ j : Fin q', CB i j * uvec (Fin.last e') j = 0 :=
              Finset.sum_eq_zero fun j _ => by simp [uvec, hUlast j]
            rw [h1, h2, add_zero]
            have hlast_w := congr_fun (liftW_last (by omega : 1 ≤ e' + 1) pvec) i
            simpa [Fin.last] using hlast_w
          · simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              zero_mul, Finset.sum_const_zero, zero_add, z, Equiv.symm_apply_apply]
            exact Finset.sum_eq_zero fun j _ => by simp [uvec, hUlast j]
    -- Since `U = 0` and `V = 0`, `ψ = 0`.
    apply LinearMap.ext
    rintro ⟨M, N⟩
    rw [hψ_repr, hUV_zero.1, hUV_zero.2]
    simp
  obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj (-CA, -CB)
  exact ⟨X, Y, congr_arg Prod.fst hXY, congr_arg Prod.snd hXY⟩

/-- Full right Kronecker splitting: if `e` is the minimal degree of a right kernel polynomial
of `(A, B)`, then `(A, B)` splits strictly as `L_e ⊕ (A₂, B₂)`. -/
private lemma kron_split_right {p q e : ℕ} {A B : Matrix (Fin p) (Fin q) ℂ}
    (hk : HasRightKerPoly A B e) (hmin : ∀ e' < e, ¬ HasRightKerPoly A B e') :
    ∃ (hp : e ≤ p) (hq : e + 1 ≤ q)
      (A₂ B₂ : Matrix (Fin (p - e)) (Fin (q - (e + 1))) ℂ),
      PencilEquiv A B
        ((rectBlockDiag (kronA e) A₂).reindex (finCongr (by omega)) (finCongr (by omega)))
        ((rectBlockDiag (kronB e) B₂).reindex (finCongr (by omega)) (finCongr (by omega))) := by
  obtain ⟨hp, hq, CA, CB, A₂, B₂, htri⟩ := kron_split_upper_tri hk hmin
  let eP : Fin (e + (p - e)) ≃ Fin p := finCongr (by omega)
  let eQ : Fin (e + 1 + (q - (e + 1))) ≃ Fin q := finCongr (by omega)
  let Atri := (Matrix.fromBlocks (kronA e) CA 0 A₂).reindex finSumFinEquiv finSumFinEquiv
  let Btri := (Matrix.fromBlocks (kronB e) CB 0 B₂).reindex finSumFinEquiv finSumFinEquiv
  have hmin_tri : ∀ e' < e, ¬ HasRightKerPoly Atri Btri e' := by
    intro e' he' hk'
    have htri' : PencilEquiv A B (Atri.reindex eP eQ) (Btri.reindex eP eQ) := by
      simpa [Atri, Btri, eP, eQ, Matrix.reindex_apply, Matrix.submatrix_submatrix] using htri
    have hk_re : HasRightKerPoly (Atri.reindex eP eQ) (Btri.reindex eP eQ) e' := by
      rcases hk' with ⟨v, ⟨j₀, hj₀⟩, h0, hstep, hlast⟩
      refine ⟨fun j => v j ∘ eQ.symm, ⟨j₀, ?_⟩, ?_, ?_, ?_⟩
      · intro hz; apply hj₀; ext k
        have := congr_fun hz (eQ k); simpa using this
      · ext i
        have h := congr_fun h0 (eP.symm i)
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Function.comp_apply, Pi.zero_apply] at h ⊢
        rw [Fintype.sum_equiv eQ.symm
          (fun k => Atri (eP.symm i) (eQ.symm k) * v 0 (eQ.symm k))
          (fun k => Atri (eP.symm i) k * v 0 k) (fun k => rfl)]
        exact h
      · intro i; ext row
        have h := congr_fun (hstep i) (eP.symm row)
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
          Matrix.submatrix_apply, Function.comp_apply, Pi.zero_apply] at h ⊢
        rw [Fintype.sum_equiv eQ.symm
          (fun k => Atri (eP.symm row) (eQ.symm k) * v i.succ (eQ.symm k))
          (fun k => Atri (eP.symm row) k * v i.succ k) (fun k => rfl)]
        rw [Fintype.sum_equiv eQ.symm
          (fun k => Btri (eP.symm row) (eQ.symm k) * v i.castSucc (eQ.symm k))
          (fun k => Btri (eP.symm row) k * v i.castSucc k) (fun k => rfl)]
        exact h
      · ext i
        have h := congr_fun hlast (eP.symm i)
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Function.comp_apply, Pi.zero_apply] at h ⊢
        rw [Fintype.sum_equiv eQ.symm
          (fun k => Btri (eP.symm i) (eQ.symm k) * v (Fin.last e') (eQ.symm k))
          (fun k => Btri (eP.symm i) k * v (Fin.last e') k) (fun k => rfl)]
        exact h
    exact hmin e' he' (hasRightKerPoly_of_pencilEquiv (pencilEquiv_symm htri') hk_re)
  obtain ⟨X, Y, hX, hY⟩ := kron_eliminate_top_right CA CB A₂ B₂ hmin_tri
  let P1 : Matrix (Fin (e + (p - e))) (Fin (e + (p - e))) ℂ :=
    (Matrix.fromBlocks 1 Y 0 1).reindex finSumFinEquiv finSumFinEquiv
  let P1inv : Matrix (Fin (e + (p - e))) (Fin (e + (p - e))) ℂ :=
    (Matrix.fromBlocks 1 (-Y) 0 1).reindex finSumFinEquiv finSumFinEquiv
  let Q1 : Matrix (Fin (e + 1 + (q - (e + 1)))) (Fin (e + 1 + (q - (e + 1)))) ℂ :=
    (Matrix.fromBlocks 1 X 0 1).reindex finSumFinEquiv finSumFinEquiv
  let Q1inv : Matrix (Fin (e + 1 + (q - (e + 1)))) (Fin (e + 1 + (q - (e + 1)))) ℂ :=
    (Matrix.fromBlocks 1 (-X) 0 1).reindex finSumFinEquiv finSumFinEquiv
  have hP1 : IsUnit P1 := by
    refine ⟨⟨P1, P1inv, ?_, ?_⟩, rfl⟩
    · simp only [P1, P1inv]; rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]; simp
    · simp only [P1, P1inv]; rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]; simp
  have hQ1 : IsUnit Q1 := by
    refine ⟨⟨Q1, Q1inv, ?_, ?_⟩, rfl⟩
    · simp only [Q1, Q1inv]; rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]; simp
    · simp only [Q1, Q1inv]; rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]; simp
  have hP1A : P1 * Atri * Q1 = rectBlockDiag (kronA e) A₂ := by
    simp only [P1, Atri, Q1, rectBlockDiag]
    rw [reindex_mul_reindex, reindex_mul_reindex, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add]
    congr 1
    have hzero : kronA e * X + (CA + Y * A₂) = 0 := by
      calc kronA e * X + (CA + Y * A₂) = (kronA e * X + Y * A₂) + CA := by abel
        _ = -CA + CA := by rw [hX]
        _ = 0 := neg_add_cancel CA
    rw [hzero]
  have hP1B : P1 * Btri * Q1 = rectBlockDiag (kronB e) B₂ := by
    simp only [P1, Btri, Q1, rectBlockDiag]
    rw [reindex_mul_reindex, reindex_mul_reindex, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add]
    congr 1
    have hzero : kronB e * X + (CB + Y * B₂) = 0 := by
      calc kronB e * X + (CB + Y * B₂) = (kronB e * X + Y * B₂) + CB := by abel
        _ = -CB + CB := by rw [hY]
        _ = 0 := neg_add_cancel CB
    rw [hzero]
  refine ⟨hp, hq, A₂, B₂, ?_⟩
  have htri' : PencilEquiv A B (Atri.reindex eP eQ) (Btri.reindex eP eQ) := by
    simpa [Atri, Btri, eP, eQ, Matrix.reindex_apply, Matrix.submatrix_submatrix] using htri
  refine pencilEquiv_trans htri' ?_
  refine ⟨P1.reindex eP eP, Q1.reindex eQ eQ, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
    exact hP1
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
    exact hQ1
  · rw [reindex_mul_reindex, reindex_mul_reindex, hP1A]
  · rw [reindex_mul_reindex, reindex_mul_reindex, hP1B]

/-! ### Part 4C: Rectangular Kronecker Reduction and General `HasDiagPlusExtra` -/

/-- A nonzero polynomial vector in the right kernel of `A + X • B` yields `HasRightKerPoly A B e`. -/
private lemma hasRightKerPoly_of_poly_ker {p q : ℕ} {A B : Matrix (Fin p) (Fin q) ℂ}
    (v_poly : Fin q → Polynomial ℂ) (hne : ∃ j, v_poly j ≠ 0)
    (hker : (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C) *ᵥ v_poly = 0) :
    ∃ e : ℕ, HasRightKerPoly A B e := by
  let e : ℕ := Finset.univ.sup fun j => (v_poly j).natDegree
  refine ⟨e, fun r j => (v_poly j).coeff r.1, ?_, ?_, ?_, ?_⟩
  · rcases hne with ⟨j₀, hj₀⟩
    have hdeg : (v_poly j₀).natDegree ≤ e :=
      Finset.le_sup (f := fun j => (v_poly j).natDegree) (Finset.mem_univ j₀)
    refine ⟨⟨(v_poly j₀).natDegree, by omega⟩, fun hz => ?_⟩
    have h0 := congr_fun hz j₀
    exact Polynomial.leadingCoeff_ne_zero.mpr hj₀ h0
  · ext i
    have hci := congr_arg (fun f : Polynomial ℂ => f.coeff 0) (congr_fun hker i)
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply, Polynomial.coeff_zero, coeff_finset_sum, add_mul,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul_zero,
      add_zero] at hci ⊢
    exact hci
  · intro r
    ext i
    have hci := congr_arg (fun f : Polynomial ℂ => f.coeff (r.1 + 1)) (congr_fun hker i)
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply, Polynomial.coeff_zero, coeff_finset_sum, add_mul,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul,
      Pi.add_apply, Fin.val_succ, Fin.val_castSucc] at hci ⊢
    rw [← Finset.sum_add_distrib]
    exact hci
  · ext i
    have hci := congr_arg (fun f : Polynomial ℂ => f.coeff (e + 1)) (congr_fun hker i)
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply, Polynomial.coeff_zero, coeff_finset_sum, add_mul,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul,
      Fin.val_last] at hci ⊢
    have hzero : ∀ j : Fin q, A i j * (v_poly j).coeff (e + 1) = 0 := by
      intro j
      have hdeg : (v_poly j).natDegree < e + 1 :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (v_poly j).natDegree) (Finset.mem_univ j))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    simp_rw [hzero, zero_add] at hci
    exact hci

/-- Clearing denominators lifts a nonzero right kernel vector over `FractionRing (Polynomial ℂ)`
to `HasRightKerPoly A B e`. -/
private lemma hasRightKerPoly_of_frac_ker {p q : ℕ} {A B : Matrix (Fin p) (Fin q) ℂ}
    (w : Fin q → FractionRing (Polynomial ℂ)) (hw : w ≠ 0)
    (hker : ((A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C).map
      (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) *ᵥ w = 0) :
    ∃ e : ℕ, HasRightKerPoly A B e := by
  let R := Polynomial ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  let num : Fin q → R := fun j => (IsLocalization.sec (nonZeroDivisors R) (w j)).1
  let den : Fin q → R := fun j => ((IsLocalization.sec (nonZeroDivisors R) (w j)).2 : R)
  have hden_ne : ∀ j, den j ≠ 0 := fun j =>
    mem_nonZeroDivisors_iff_ne_zero.mp (IsLocalization.sec (nonZeroDivisors R) (w j)).2.2
  have hspec : ∀ j, ι (num j) = w j * ι (den j) := fun j =>
    (IsLocalization.sec_spec (M := nonZeroDivisors R) (w j)).symm
  let D : R := ∏ j : Fin q, den j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
  let v_poly : Fin q → R := fun j => num j * ∏ k ∈ Finset.univ.erase j, den k
  have hv_map : ∀ j, ι (v_poly j) = ι D * w j := by
    intro j
    have hD_split : D = den j * ∏ k ∈ Finset.univ.erase j, den k :=
      (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ j)).symm
    simp only [v_poly, map_mul, hspec j, hD_split]
    ring
  have hv_ne : ∃ j, v_poly j ≠ 0 := by
    have hex : ∃ j, w j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (funext hall)
    rcases hex with ⟨j, hj⟩
    refine ⟨j, fun h0 => ?_⟩
    have h1 : ι D * w j = 0 := by rw [← hv_map j, h0, map_zero]
    have hιD : ι D ≠ 0 := fun h => hD_ne (hι_inj (by rw [h, map_zero]))
    exact (mul_ne_zero hιD hj) h1
  have hv_ker : (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C) *ᵥ v_poly = 0 := by
    funext i
    apply hι_inj
    rw [Pi.zero_apply, map_zero]
    have h1 : ι (((A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C) *ᵥ v_poly) i) =
        ι D * (((A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C).map ι) *ᵥ w) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hv_map,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, congr_fun hker i, Pi.zero_apply, mul_zero]
  exact hasRightKerPoly_of_poly_ker v_poly hv_ne hv_ker

/-- Any rectangular pencil with strictly more columns than rows (`p < q`) admits a right kernel
polynomial. -/
private lemma exists_rightKerPoly_of_lt {p q : ℕ} (hpq : p < q)
    (A B : Matrix (Fin p) (Fin q) ℂ) : ∃ e : ℕ, HasRightKerPoly A B e := by
  let R := Polynomial ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  let M_K : Matrix (Fin p) (Fin q) K :=
    (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C).map ι
  have hker_pos : 0 < Module.finrank K (LinearMap.ker M_K.mulVecLin) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker M_K.mulVecLin
    have hdom : Module.finrank K (Fin q → K) = q := Module.finrank_fin_fun K
    have hcod : Module.finrank K (LinearMap.range M_K.mulVecLin) ≤ p := by
      calc Module.finrank K (LinearMap.range M_K.mulVecLin)
          ≤ Module.finrank K (Fin p → K) := Submodule.finrank_le _
        _ = p := Module.finrank_fin_fun K
    omega
  have hker_ne : LinearMap.ker M_K.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact hasRightKerPoly_of_frac_ker w hw_ne hw_mem

/-- Every square pencil `(A, B)` is either regular or admits a right kernel polynomial. -/
private lemma exists_rightKerPoly_or_regular_square {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∃ α β : ℂ, IsUnit (α • A + β • B)) ∨ (∃ e : ℕ, HasRightKerPoly A B e) := by
  let R := Polynomial ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  let M_poly : Matrix (Fin n) (Fin n) R :=
    A.map Polynomial.C + (Polynomial.X : R) • B.map Polynomial.C
  by_cases hdet : M_poly.det = 0
  · right
    have hdetK : (M_poly.map ι).det = 0 := by
      change (ι.mapMatrix M_poly).det = 0
      rw [← RingHom.map_det ι M_poly, hdet, map_zero]
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetK
    exact hasRightKerPoly_of_frac_ker w hw_ne hw_ker
  · left
    have hfin : {t : ℂ | M_poly.det.eval t = 0}.Finite := by
      refine M_poly.det.roots.toFinset.finite_toSet.subset fun t ht => ?_
      simp only [Set.mem_ofPred_eq] at ht
      simp [Polynomial.mem_roots hdet, ht]
    have hinf : (Set.univ : Set ℂ).Infinite := Set.infinite_univ
    obtain ⟨t, -, ht⟩ := (hinf.sdiff hfin).nonempty
    simp only [Set.mem_ofPred_eq] at ht
    refine ⟨1, t, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det]
    have heq : (1 : ℂ) • A + t • B = M_poly.map (Polynomial.evalRingHom t) := by
      ext i j
      simp [M_poly]
      ring
    rw [heq]
    change IsUnit ((Polynomial.evalRingHom t).mapMatrix M_poly).det
    rw [← RingHom.map_det (Polynomial.evalRingHom t) M_poly]
    exact isUnit_iff_ne_zero.mpr ht

/-- Every `n × n` complex matrix pencil `(A, B)` satisfies `HasDiagPlusExtra A B (n / 2)`
(Atkinson–Stephens 1979 / Kronecker canonical reduction). -/
private lemma hasDiagPlusExtra_general :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), HasDiagPlusExtra A B (n / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B
    rcases exists_rightKerPoly_or_regular_square A B with hreg | hker
    · exact hasDiagPlusExtra_of_regular A B hreg
    · classical
      let e := Nat.find hker
      have hk : HasRightKerPoly A B e := Nat.find_spec hker
      have hmin : ∀ e' < e, ¬ HasRightKerPoly A B e' := fun e' he' => Nat.find_min hker he'
      obtain ⟨hp, hq, A₁, B₁, hsplit1⟩ := kron_split_right hk hmin
      have hker1 : ∃ h : ℕ, HasRightKerPoly A₁ᵀ B₁ᵀ h :=
        exists_rightKerPoly_of_lt (by omega : n - (e + 1) < n - e) A₁ᵀ B₁ᵀ
      let h := Nat.find hker1
      have hk1 : HasRightKerPoly A₁ᵀ B₁ᵀ h := Nat.find_spec hker1
      have hmin1 : ∀ h' < h, ¬ HasRightKerPoly A₁ᵀ B₁ᵀ h' := fun h' hh' => Nat.find_min hker1 hh'
      obtain ⟨hp1, hq1, A₂', B₂', hsplit2⟩ := kron_split_right hk1 hmin1
      let m : ℕ := n - (e + h + 1)
      have hm_lt : m < n := by omega
      let eR2 : Fin (n - e - (h + 1)) ≃ Fin m := finCongr (by omega)
      let eC2 : Fin (n - (e + 1) - h) ≃ Fin m := finCongr (by omega)
      let A₂ : Matrix (Fin m) (Fin m) ℂ := (A₂')ᵀ.reindex eR2 eC2
      let B₂ : Matrix (Fin m) (Fin m) ℂ := (B₂')ᵀ.reindex eR2 eC2
      -- Transpose `hsplit2` to get `(A₁, B₁) ~ (L_hᵀ ⊕ (A₂, B₂))`.
      let eH1 : Fin (h + 1 + (n - e - (h + 1))) ≃ Fin (n - e) := finCongr (by omega)
      let eH0 : Fin (h + (n - (e + 1) - h)) ≃ Fin (n - (e + 1)) := finCongr (by omega)
      let eM1 : Fin (h + 1 + m) ≃ Fin (n - e) := finCongr (by omega)
      let eM0 : Fin (h + m) ≃ Fin (n - (e + 1)) := finCongr (by omega)
      have hsplit2_T : PencilEquiv A₁ B₁
          ((rectBlockDiag (kronA h)ᵀ A₂).reindex eM1 eM0)
          ((rectBlockDiag (kronB h)ᵀ B₂).reindex eM1 eM0) := by
        have hT := pencilEquiv_transpose hsplit2
        simp only [Matrix.transpose_transpose] at hT
        have h1 : ∀ x : Fin (n - e),
            finSumFinEquiv.symm (eH1.symm x) =
            match finSumFinEquiv.symm (eM1.symm x) with
            | Sum.inl a => Sum.inl a
            | Sum.inr b => Sum.inr (eR2.symm b) := by
          intro x
          rcases hx : finSumFinEquiv.symm (eM1.symm x) with a | b
          · have hv : x.1 = a.1 := by
              have := congr_arg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hx)
              simpa [eM1] using this
            apply finSumFinEquiv.injective
            ext; simp [eH1, hv]
          · have hv : x.1 = h + 1 + b.1 := by
              have := congr_arg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hx)
              simpa [eM1] using this
            apply finSumFinEquiv.injective
            ext; simp [eH1, eR2, hv]
        have h2 : ∀ y : Fin (n - (e + 1)),
            finSumFinEquiv.symm (eH0.symm y) =
            match finSumFinEquiv.symm (eM0.symm y) with
            | Sum.inl a => Sum.inl a
            | Sum.inr b => Sum.inr (eC2.symm b) := by
          intro y
          rcases hy : finSumFinEquiv.symm (eM0.symm y) with a | b
          · have hv : y.1 = a.1 := by
              have := congr_arg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hy)
              simpa [eM0] using this
            apply finSumFinEquiv.injective
            ext; simp [eH0, hv]
          · have hv : y.1 = h + b.1 := by
              have := congr_arg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hy)
              simpa [eM0] using this
            apply finSumFinEquiv.injective
            ext; simp [eH0, eC2, hv]
        have hAeq : ((rectBlockDiag (kronA h) A₂').reindex eH0 eH1)ᵀ =
            (rectBlockDiag (kronA h)ᵀ A₂).reindex eM1 eM0 := by
          ext i j
          simp only [Matrix.transpose_apply, rectBlockDiag, Matrix.reindex_apply,
            Matrix.submatrix_apply]
          rw [h1 i, h2 j]
          rcases finSumFinEquiv.symm (eM1.symm i) with a | b <;>
            rcases finSumFinEquiv.symm (eM0.symm j) with c | d <;>
            simp [A₂]
        have hBeq : ((rectBlockDiag (kronB h) B₂').reindex eH0 eH1)ᵀ =
            (rectBlockDiag (kronB h)ᵀ B₂).reindex eM1 eM0 := by
          ext i j
          simp only [Matrix.transpose_apply, rectBlockDiag, Matrix.reindex_apply,
            Matrix.submatrix_apply]
          rw [h1 i, h2 j]
          rcases finSumFinEquiv.symm (eM1.symm i) with a | b <;>
            rcases finSumFinEquiv.symm (eM0.symm j) with c | d <;>
            simp [B₂]
        rw [hAeq, hBeq] at hT
        exact hT
      -- Combine `hsplit1` and `hsplit2_T` to show `(A, B) ~ kronPair e h ⊕ (A₂, B₂)`.
      let eN : Fin ((e + h + 1) + m) ≃ Fin n := finCongr (by omega)
      have hcomb : PencilEquiv A B
          ((Matrix.fromBlocks (kronPairA e h) 0 0 A₂).reindex
            (finSumFinEquiv.trans eN) (finSumFinEquiv.trans eN))
          ((Matrix.fromBlocks (kronPairB e h) 0 0 B₂).reindex
            (finSumFinEquiv.trans eN) (finSumFinEquiv.trans eN)) := by
        have hstep := pencilEquiv_rectBlockDiag (pencilEquiv_refl (kronA e) (kronB e)) hsplit2_T
        let eP : Fin (e + (n - e)) ≃ Fin n := finCongr (by omega)
        let eQ : Fin (e + 1 + (n - (e + 1))) ≃ Fin n := finCongr (by omega)
        have hstep_re : PencilEquiv
            ((rectBlockDiag (kronA e) A₁).reindex eP eQ)
            ((rectBlockDiag (kronB e) B₁).reindex eP eQ)
            ((rectBlockDiag (kronA e) ((rectBlockDiag (kronA h)ᵀ A₂).reindex eM1 eM0)).reindex eP eQ)
            ((rectBlockDiag (kronB e) ((rectBlockDiag (kronB h)ᵀ B₂).reindex eM1 eM0)).reindex eP eQ) := by
          rcases hstep with ⟨P, Q, hP, hQ, hA, hB⟩
          refine ⟨P.reindex eP eP, Q.reindex eQ eQ, ?_, ?_, ?_, ?_⟩
          · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
            exact hP
          · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
            exact hQ
          · rw [reindex_mul_reindex, reindex_mul_reindex, hA]
          · rw [reindex_mul_reindex, reindex_mul_reindex, hB]
        have htrans := pencilEquiv_trans hsplit1 hstep_re
        -- The two reindexed block-diagonal matrices are entrywise equal!
        have hAssoc : ∀ {KA : Matrix (Fin e) (Fin (e + 1)) ℂ}
            {KH : Matrix (Fin (h + 1)) (Fin h) ℂ}
            {M₂ : Matrix (Fin m) (Fin m) ℂ},
            (rectBlockDiag KA ((rectBlockDiag KH M₂).reindex eM1 eM0)).reindex eP eQ =
            (Matrix.fromBlocks
              ((Matrix.fromBlocks KA 0 0 KH).reindex
                (finSumFinEquiv.trans (finCongr (by omega)))
                (finSumFinEquiv.trans (finCongr (by omega))))
              0 0 M₂).reindex
              (finSumFinEquiv.trans eN) (finSumFinEquiv.trans eN) := by
          intro KA KH M₂
          ext i j
          simp only [rectBlockDiag, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_trans_apply, eM1, eM0, eN, finCongr_symm]
          by_cases hi1 : i.1 < e
          · have hL1 : finSumFinEquiv.symm (eP.symm i) = Sum.inl ⟨i.1, hi1⟩ := by
              apply finSumFinEquiv.injective; ext; simp [eP]
            have hR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm i) =
                Sum.inl ⟨i.1, by omega⟩ := by
              apply finSumFinEquiv.injective; ext; simp
            have hR1' : finSumFinEquiv.symm (⟨i.1, by omega⟩ : Fin (e + (h + 1))) =
                Sum.inl ⟨i.1, hi1⟩ := by
              apply finSumFinEquiv.injective; ext; simp
            rw [hL1, hR1]
            by_cases hj1 : j.1 < e + 1
            · have hC1 : finSumFinEquiv.symm (eQ.symm j) = Sum.inl ⟨j.1, hj1⟩ := by
                apply finSumFinEquiv.injective; ext; simp [eQ]
              have hCR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm j) =
                  Sum.inl ⟨j.1, by omega⟩ := by
                apply finSumFinEquiv.injective; ext; simp
              have hCR1' : finSumFinEquiv.symm (⟨j.1, by omega⟩ : Fin ((e + 1) + h)) =
                  Sum.inl ⟨j.1, hj1⟩ := by
                apply finSumFinEquiv.injective; ext; simp
              rw [hC1, hCR1]; simp [hR1', hCR1']
            · by_cases hj2 : j.1 < e + h + 1
              · have hC1 : finSumFinEquiv.symm (eQ.symm j) = Sum.inr ⟨j.1 - (e + 1), by omega⟩ := by
                  apply finSumFinEquiv.injective; ext; simp [eQ]; omega
                have hCR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm j) =
                    Sum.inl ⟨j.1, by omega⟩ := by
                  apply finSumFinEquiv.injective; ext; simp
                have hCR1' : finSumFinEquiv.symm (⟨j.1, by omega⟩ : Fin ((e + 1) + h)) =
                    Sum.inr ⟨j.1 - (e + 1), by omega⟩ := by
                  apply finSumFinEquiv.injective; ext; simp; omega
                rw [hC1, hCR1]; simp [hR1', hCR1']
              · have hC1 : finSumFinEquiv.symm (eQ.symm j) = Sum.inr ⟨j.1 - (e + 1), by omega⟩ := by
                  apply finSumFinEquiv.injective; ext; simp [eQ]; omega
                have hCR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm j) =
                    Sum.inr ⟨j.1 - (e + h + 1), by omega⟩ := by
                  apply finSumFinEquiv.injective; ext; simp; omega
                rw [hC1, hCR1]; simp
          · by_cases hi2 : i.1 < e + h + 1
            · have hL1 : finSumFinEquiv.symm (eP.symm i) = Sum.inr ⟨i.1 - e, by omega⟩ := by
                apply finSumFinEquiv.injective; ext; simp [eP]; omega
              have hL2 : finSumFinEquiv.symm (⟨i.1 - e, by omega⟩ : Fin ((h + 1) + m)) =
                  Sum.inl ⟨i.1 - e, by omega⟩ := by
                apply finSumFinEquiv.injective; ext; simp
              have hR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm i) =
                  Sum.inl ⟨i.1, by omega⟩ := by
                apply finSumFinEquiv.injective; ext; simp
              have hR1' : finSumFinEquiv.symm (⟨i.1, by omega⟩ : Fin (e + (h + 1))) =
                  Sum.inr ⟨i.1 - e, by omega⟩ := by
                apply finSumFinEquiv.injective; ext; simp; omega
              rw [hL1, hR1]
              by_cases hj1 : j.1 < e + 1
              · have hC1 : finSumFinEquiv.symm (eQ.symm j) = Sum.inl ⟨j.1, hj1⟩ := by
                  apply finSumFinEquiv.injective; ext; simp [eQ]
                have hCR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm j) =
                    Sum.inl ⟨j.1, by omega⟩ := by
                  apply finSumFinEquiv.injective; ext; simp
                have hCR1' : finSumFinEquiv.symm (⟨j.1, by omega⟩ : Fin ((e + 1) + h)) =
                    Sum.inl ⟨j.1, hj1⟩ := by
                  apply finSumFinEquiv.injective; ext; simp
                rw [hC1, hCR1]; simp [hR1', hCR1']
              · by_cases hj2 : j.1 < e + h + 1
                · have hC1 : finSumFinEquiv.symm (eQ.symm j) = Sum.inr ⟨j.1 - (e + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp [eQ]; omega
                  have hC2 : finSumFinEquiv.symm (⟨j.1 - (e + 1), by omega⟩ : Fin (h + m)) =
                      Sum.inl ⟨j.1 - (e + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp
                  have hCR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm j) =
                      Sum.inl ⟨j.1, by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp
                  have hCR1' : finSumFinEquiv.symm (⟨j.1, by omega⟩ : Fin ((e + 1) + h)) =
                      Sum.inr ⟨j.1 - (e + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp; omega
                  rw [hC1, hCR1]; simp [hL2, hC2, hR1', hCR1']
                · have hC1 : finSumFinEquiv.symm (eQ.symm j) = Sum.inr ⟨j.1 - (e + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp [eQ]; omega
                  have hC2 : finSumFinEquiv.symm (⟨j.1 - (e + 1), by omega⟩ : Fin (h + m)) =
                      Sum.inr ⟨j.1 - (e + h + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp; omega
                  have hCR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm j) =
                      Sum.inr ⟨j.1 - (e + h + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp; omega
                  rw [hC1, hCR1]; simp [hL2, hC2]
            · have hL1 : finSumFinEquiv.symm (eP.symm i) = Sum.inr ⟨i.1 - e, by omega⟩ := by
                apply finSumFinEquiv.injective; ext; simp [eP]; omega
              have hL2 : finSumFinEquiv.symm (⟨i.1 - e, by omega⟩ : Fin ((h + 1) + m)) =
                  Sum.inr ⟨i.1 - (e + h + 1), by omega⟩ := by
                apply finSumFinEquiv.injective; ext; simp; omega
              have hR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm i) =
                  Sum.inr ⟨i.1 - (e + h + 1), by omega⟩ := by
                apply finSumFinEquiv.injective; ext; simp; omega
              rw [hL1, hR1]
              by_cases hj1 : j.1 < e + 1
              · have hC1 : finSumFinEquiv.symm (eQ.symm j) = Sum.inl ⟨j.1, hj1⟩ := by
                  apply finSumFinEquiv.injective; ext; simp [eQ]
                have hCR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm j) =
                    Sum.inl ⟨j.1, by omega⟩ := by
                  apply finSumFinEquiv.injective; ext; simp
                rw [hC1, hCR1]; simp
              · by_cases hj2 : j.1 < e + h + 1
                · have hC1 : finSumFinEquiv.symm (eQ.symm j) = Sum.inr ⟨j.1 - (e + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp [eQ]; omega
                  have hC2 : finSumFinEquiv.symm (⟨j.1 - (e + 1), by omega⟩ : Fin (h + m)) =
                      Sum.inl ⟨j.1 - (e + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp
                  have hCR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm j) =
                      Sum.inl ⟨j.1, by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp
                  rw [hC1, hCR1]; simp [hL2, hC2]
                · have hC1 : finSumFinEquiv.symm (eQ.symm j) = Sum.inr ⟨j.1 - (e + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp [eQ]; omega
                  have hC2 : finSumFinEquiv.symm (⟨j.1 - (e + 1), by omega⟩ : Fin (h + m)) =
                      Sum.inr ⟨j.1 - (e + h + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp; omega
                  have hCR1 : finSumFinEquiv.symm (finCongr (by omega : (e + h + 1) + m = n).symm j) =
                      Sum.inr ⟨j.1 - (e + h + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; ext; simp; omega
                  rw [hC1, hCR1]; simp [hL2, hC2]
        rw [hAssoc, hAssoc] at htrans
        exact htrans
      have hpair : HasDiagPlusExtra (kronPairA e h) (kronPairB e h) ((e + h + 1) / 2) :=
        hasDiagPlusExtra_kronPair e h
      have hrem : HasDiagPlusExtra A₂ B₂ (m / 2) := ih m hm_lt A₂ B₂
      have hblk := hasDiagPlusExtra_of_blockDiag (kronPairA e h) (kronPairB e h) A₂ B₂ hpair hrem
      have hre := hasDiagPlusExtra_reindex eN hblk
      have hre' : HasDiagPlusExtra
          ((Matrix.fromBlocks (kronPairA e h) 0 0 A₂).reindex
            (finSumFinEquiv.trans eN) (finSumFinEquiv.trans eN))
          ((Matrix.fromBlocks (kronPairB e h) 0 0 B₂).reindex
            (finSumFinEquiv.trans eN) (finSumFinEquiv.trans eN))
          ((e + h + 1) / 2 + m / 2) := by
        simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using hre
      have heq_res := hasDiagPlusExtra_of_pencilEquiv hcomb hre'
      exact hasDiagPlusExtra_mono (by omega : (e + h + 1) / 2 + m / 2 ≤ n / 2) heq_res

/-! ### Part 5: Single-Slice Diagonalization and Main Theorem Assembly -/

/-- Any `n × n` complex matrix is two-sided equivalent to a diagonal matrix (rank normal form). -/
private lemma exists_equiv_diagonal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (P Q : Matrix (Fin n) (Fin n) ℂ), IsUnit P ∧ IsUnit Q ∧
      ∃ d : Fin n → ℂ, P * M * Q = Matrix.diagonal d := by
  let K : Submodule ℂ (Fin n → ℂ) := LinearMap.ker M.mulVecLin
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
  let r : ℕ := Module.finrank ℂ W
  let s : ℕ := Module.finrank ℂ K
  have hrs : r + s = n := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hKW.symm
    have h2 : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
    omega
  let bW : Module.Basis (Fin r) ℂ W := Module.finBasis ℂ W
  let bK : Module.Basis (Fin s) ℂ K := Module.finBasis ℂ K
  -- Build invertible `Q` with first `r` columns `bW` and last `s` columns `bK`.
  let qCols : Fin n → Fin n → ℂ := fun j =>
    match finSumFinEquiv.symm (finCongr hrs.symm j) with
    | Sum.inl j₁ => (bW j₁).1
    | Sum.inr j₂ => (bK j₂).1
  have hqCols_li : LinearIndependent ℂ qCols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (∑ j₁ : Fin r, c (finCongr hrs (finSumFinEquiv (Sum.inl j₁))) • (bW j₁).1) +
        (∑ j₂ : Fin s, c (finCongr hrs (finSumFinEquiv (Sum.inr j₂))) • (bK j₂).1) = 0 := by
      have hre := Fintype.sum_equiv (finSumFinEquiv.trans (finCongr hrs)).symm
        (fun j : Fin n => c j • qCols j)
        (fun x : Fin r ⊕ Fin s => c (finCongr hrs (finSumFinEquiv x)) •
          qCols (finCongr hrs (finSumFinEquiv x)))
        (fun j => by simp)
      rw [hre, Fintype.sum_sum_type] at hc
      simpa [qCols] using hc
    have hW_mem : (∑ j₁ : Fin r, c (finCongr hrs (finSumFinEquiv (Sum.inl j₁))) • (bW j₁).1) ∈ W :=
      Submodule.sum_mem W fun j₁ _ => Submodule.smul_mem W _ (bW j₁).2
    have hK_mem : (∑ j₂ : Fin s, c (finCongr hrs (finSumFinEquiv (Sum.inr j₂))) • (bK j₂).1) ∈ K :=
      Submodule.sum_mem K fun j₂ _ => Submodule.smul_mem K _ (bK j₂).2
    have hW_eq : (∑ j₁ : Fin r, c (finCongr hrs (finSumFinEquiv (Sum.inl j₁))) • (bW j₁).1) =
        -(∑ j₂ : Fin s, c (finCongr hrs (finSumFinEquiv (Sum.inr j₂))) • (bK j₂).1) :=
      eq_neg_of_add_eq_zero_left hsum
    have hW_in_K : (∑ j₁ : Fin r, c (finCongr hrs (finSumFinEquiv (Sum.inl j₁))) • (bW j₁).1) ∈ K := by
      rw [hW_eq]; exact Submodule.neg_mem K hK_mem
    have hW0 : (∑ j₁ : Fin r, c (finCongr hrs (finSumFinEquiv (Sum.inl j₁))) • (bW j₁).1) = 0 :=
      Submodule.disjoint_def.mp hKW.disjoint _ hW_in_K hW_mem
    have hK0 : (∑ j₂ : Fin s, c (finCongr hrs (finSumFinEquiv (Sum.inr j₂))) • (bK j₂).1) = 0 := by
      rw [hW0, zero_add] at hsum; exact hsum
    have hcW : ∀ j₁ : Fin r, c (finCongr hrs (finSumFinEquiv (Sum.inl j₁))) = 0 := by
      have hW0' : (∑ j₁ : Fin r, c (finCongr hrs (finSumFinEquiv (Sum.inl j₁))) • bW j₁) = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum] using hW0
      exact Fintype.linearIndependent_iff.mp bW.linearIndependent _ hW0'
    have hcK : ∀ j₂ : Fin s, c (finCongr hrs (finSumFinEquiv (Sum.inr j₂))) = 0 := by
      have hK0' : (∑ j₂ : Fin s, c (finCongr hrs (finSumFinEquiv (Sum.inr j₂))) • bK j₂) = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum] using hK0
      exact Fintype.linearIndependent_iff.mp bK.linearIndependent _ hK0'
    intro j
    rcases hj : finSumFinEquiv.symm (finCongr hrs.symm j) with j₁ | j₂
    · have hj' : finCongr hrs (finSumFinEquiv (Sum.inl j₁)) = j := by
        rw [← hj]; simp
      rw [← hj']; exact hcW j₁
    · have hj' : finCongr hrs (finSumFinEquiv (Sum.inr j₂)) = j := by
        rw [← hj]; simp
      rw [← hj']; exact hcK j₂
  obtain ⟨_, Q, hQ, hQ_col⟩ := exists_isUnit_matrix_extending qCols hqCols_li
  -- `M *ᵥ (bW ·).1` is linearly independent since `W ∩ K = ⊥`.
  have hMW_li : LinearIndependent ℂ (fun j₁ : Fin r => M *ᵥ (bW j₁).1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmemK : (∑ j₁ : Fin r, c j₁ • (bW j₁).1) ∈ K := by
      change M *ᵥ (∑ j₁ : Fin r, c j₁ • (bW j₁).1) = 0
      simpa [Matrix.mulVec_sum, Matrix.mulVec_smul] using hc
    have hmemW : (∑ j₁ : Fin r, c j₁ • (bW j₁).1) ∈ W :=
      Submodule.sum_mem W fun j₁ _ => Submodule.smul_mem W _ (bW j₁).2
    have h0 : (∑ j₁ : Fin r, c j₁ • (bW j₁).1) = 0 :=
      Submodule.disjoint_def.mp hKW.disjoint _ hmemK hmemW
    have h0' : (∑ j₁ : Fin r, c j₁ • bW j₁) = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum] using h0
    exact Fintype.linearIndependent_iff.mp bW.linearIndependent _ h0'
  obtain ⟨hrn, P0, hP0, hP0_col⟩ := exists_isUnit_matrix_extending (fun j₁ : Fin r => M *ᵥ (bW j₁).1) hMW_li
  rcases hP0 with ⟨uP, huP⟩
  let P : Matrix (Fin n) (Fin n) ℂ := ↑uP⁻¹
  have hP : IsUnit P := Units.isUnit uP⁻¹
  have hPP0 : P * P0 = 1 := by rw [← huP]; exact Units.inv_mul uP
  refine ⟨P, Q, hP, hQ, fun i => if i.1 < r then 1 else 0, ?_⟩
  ext i j
  have hQej : Q *ᵥ Pi.single j 1 = qCols j := by
    ext row
    simpa [Matrix.mulVec_single] using hQ_col j row
  have hcol : (P * M * Q) i j = (P *ᵥ (M *ᵥ qCols j)) i := by
    have h1 : (P * M * Q) i j = ((P * M * Q) *ᵥ Pi.single j 1) i := by
      simp [Matrix.mulVec_single]
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQej]
  rw [hcol, Matrix.diagonal_apply]
  by_cases hjr : j.1 < r
  · have hq : qCols j = (bW ⟨j.1, hjr⟩).1 := by
      have hidx : finSumFinEquiv.symm (finCongr hrs.symm j) = Sum.inl ⟨j.1, hjr⟩ := by
        apply finSumFinEquiv.injective; ext; simp
      simp only [qCols, hidx]
    have hP0j : P0 *ᵥ Pi.single j 1 = M *ᵥ (bW ⟨j.1, hjr⟩).1 := by
      ext row
      have h := hP0_col ⟨j.1, hjr⟩ row
      simpa [Matrix.mulVec_single] using h
    rw [hq, ← hP0j, Matrix.mulVec_mulVec, hPP0, Matrix.one_mulVec, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp [hjr]
    · simp [hij]
  · have hq : qCols j = (bK ⟨j.1 - r, by omega⟩).1 := by
      have hidx : finSumFinEquiv.symm (finCongr hrs.symm j) = Sum.inr ⟨j.1 - r, by omega⟩ := by
        apply finSumFinEquiv.injective; ext; simp; omega
      simp only [qCols, hidx]
    have hMq0 : M *ᵥ qCols j = 0 := by
      rw [hq]
      exact (bK ⟨j.1 - r, by omega⟩).2
    rw [hMq0, Matrix.mulVec_zero, Pi.zero_apply]
    by_cases hij : i = j
    · subst hij; simp [hjr]
    · simp [hij]

/-- Combine `p` prefix slices (each `diagonal + extra` shared rank-1 matrices) with `k` pairs of
slices (each pair via `exists_diag_simul_diag`) into `HasRankOneSpan` of size `n + extra + k * n`. -/
private lemma hasRankOneSpan_of_prefix_and_pairs {m n p extra k : ℕ}
    (hm : m = p + 2 * k)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (uPre vPre : Fin extra → Fin n → ℂ)
    (hPre : ∀ s : Fin m, s.1 < p →
      ∃ (d : Fin n → ℂ) (c : Fin extra → ℂ),
        A s = Matrix.diagonal d + ∑ t : Fin extra, c t • rankOneMat (uPre t) (vPre t)) :
    HasRankOneSpan A (n + extra + k * n) := by
  classical
  -- For each pair `j : Fin k`, apply `exists_diag_simul_diag` to `(A (p + 2j), A (p + 2j + 1))`.
  have hPair : ∀ j : Fin k,
      ∃ (dX dY : Fin n → ℂ) (u v : Fin n → Fin n → ℂ) (cX cY : Fin n → ℂ),
        A ⟨p + 2 * j.1, by omega⟩ =
          Matrix.diagonal dX + ∑ t : Fin n, cX t • rankOneMat (u t) (v t) ∧
        A ⟨p + 2 * j.1 + 1, by omega⟩ =
          Matrix.diagonal dY + ∑ t : Fin n, cY t • rankOneMat (u t) (v t) := fun j =>
    exists_diag_simul_diag (A ⟨p + 2 * j.1, by omega⟩) (A ⟨p + 2 * j.1 + 1, by omega⟩)
  choose dX dY uPair vPair cX cY hPairX hPairY using hPair
  -- Define the shared pool of `R = n + extra + k * n` rank-1 matrices.
  let ePool : Fin n ⊕ Fin extra ⊕ (Fin k × Fin n) ≃ Fin (n + extra + k * n) :=
    ((Equiv.sumAssoc (Fin n) (Fin extra) (Fin k × Fin n)).symm.trans
      (Equiv.sumCongr finSumFinEquiv (finProdFinEquiv))).trans finSumFinEquiv
  let uPool : Fin (n + extra + k * n) → Fin n → ℂ := fun idx =>
    match ePool.symm idx with
    | Sum.inl i => Pi.single i 1
    | Sum.inr (Sum.inl t) => uPre t
    | Sum.inr (Sum.inr (j, t)) => uPair j t
  let vPool : Fin (n + extra + k * n) → Fin n → ℂ := fun idx =>
    match ePool.symm idx with
    | Sum.inl i => Pi.single i 1
    | Sum.inr (Sum.inl t) => vPre t
    | Sum.inr (Sum.inr (j, t)) => vPair j t
  suffices hEach : ∀ s : Fin m, ∃ c : Fin (n + extra + k * n) → ℂ,
      A s = ∑ idx : Fin (n + extra + k * n), c idx • rankOneMat (uPool idx) (vPool idx) by
    choose c hc using hEach
    exact ⟨uPool, vPool, c, hc⟩
  intro s
  let coeffPool (fD : Fin n → ℂ) (fE : Fin extra → ℂ) (fP : Fin k × Fin n → ℂ)
      (idx : Fin (n + extra + k * n)) : ℂ :=
    match ePool.symm idx with
    | Sum.inl i => fD i
    | Sum.inr (Sum.inl t) => fE t
    | Sum.inr (Sum.inr jt) => fP jt
  have hsum_pool : ∀ (fD : Fin n → ℂ) (fE : Fin extra → ℂ) (fP : Fin k × Fin n → ℂ),
      (∑ idx : Fin (n + extra + k * n),
        coeffPool fD fE fP idx • rankOneMat (uPool idx) (vPool idx)) =
      Matrix.diagonal fD +
      (∑ t : Fin extra, fE t • rankOneMat (uPre t) (vPre t)) +
      (∑ j : Fin k, ∑ t : Fin n, fP (j, t) • rankOneMat (uPair j t) (vPair j t)) := by
    intro fD fE fP
    rw [Fintype.sum_equiv ePool.symm
      (fun idx => coeffPool fD fE fP idx • rankOneMat (uPool idx) (vPool idx))
      (fun x => coeffPool fD fE fP (ePool x) • rankOneMat (uPool (ePool x)) (vPool (ePool x)))
      (fun idx => by simp)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [coeffPool, uPool, vPool, Equiv.symm_apply_apply]
    rw [← diagonal_eq_sum_rankOne fD, add_assoc]
  by_cases hs : s.1 < p
  · obtain ⟨d, c, hAs⟩ := hPre s hs
    refine ⟨coeffPool d c (fun _ => 0), ?_⟩
    rw [hsum_pool]
    simp [hAs]
  · let j : Fin k := ⟨(s.1 - p) / 2, by omega⟩
    by_cases hpar : (s.1 - p) % 2 = 0
    · have hs_eq : s = ⟨p + 2 * j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      refine ⟨coeffPool (dX j) 0 (fun jt => if jt.1 = j then cX j jt.2 else 0), ?_⟩
      rw [hsum_pool]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, hs_eq, hPairX j]
      · intro j' _ hj'
        exact Finset.sum_eq_zero fun t _ => by simp [hj']
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hs_eq : s = ⟨p + 2 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      refine ⟨coeffPool (dY j) 0 (fun jt => if jt.1 = j then cY j jt.2 else 0), ?_⟩
      rw [hsum_pool]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, hs_eq, hPairY j]
      · intro j' _ hj'
        exact Finset.sum_eq_zero fun t _ => by simp [hj']
      · intro h; exact absurd (Finset.mem_univ _) h

end Helpers

/-- Every complex $m \times n \times n$ tensor has rank at most
$\lfloor (m+1)n/2 \rfloor$ for $m,n \geq 3$ [BFZ24, (4.22)]. -/
theorem cprank_le_of_square_slices {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (T : Holor ℂ [m, n, n]) : T.cprank ≤ (m + 1) * n / 2 := by
  have _ := hn
  apply cprank_le_of_hasRankOneSpan T
  let A := tensorSlices T
  by_cases hodd : m % 2 = 1
  · let k : ℕ := (m - 1) / 2
    have hm_eq : m = 1 + 2 * k := by omega
    obtain ⟨P, Q, hP, hQ, d0, hd0⟩ := exists_equiv_diagonal (A ⟨0, by omega⟩)
    have hspan : HasRankOneSpan (fun s => P * A s * Q) (n + 0 + k * n) := by
      refine hasRankOneSpan_of_prefix_and_pairs hm_eq (fun s => P * A s * Q)
        (fun x => Fin.elim0 x) (fun x => Fin.elim0 x) ?_
      intro s hs
      have hs0 : s = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      refine ⟨d0, fun x => Fin.elim0 x, ?_⟩
      simp [hs0, hd0]
    have hspan' : HasRankOneSpan A (n + 0 + k * n) :=
      hasRankOneSpan_of_equiv A P Q hP hQ hspan
    have hr : n + 0 + k * n = (m + 1) * n / 2 := by
      have h1 : (m + 1) * n = 2 * ((k + 1) * n) := by
        have : m + 1 = 2 * (k + 1) := by omega
        rw [this]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      ring
    rwa [← hr]
  · let k : ℕ := (m - 2) / 2
    have hm_eq : m = 2 + 2 * k := by omega
    obtain ⟨P, Q, hP, hQ, uPre, vPre, dA, dB, cA, cB, hA, hB⟩ :=
      hasDiagPlusExtra_general n (A ⟨0, by omega⟩) (A ⟨1, by omega⟩)
    have hspan : HasRankOneSpan (fun s => P * A s * Q) (n + n / 2 + k * n) := by
      refine hasRankOneSpan_of_prefix_and_pairs hm_eq (fun s => P * A s * Q)
        uPre vPre ?_
      intro s hs
      by_cases hs0 : s.1 = 0
      · have hseq : s = ⟨0, by omega⟩ := Fin.ext hs0
        exact ⟨dA, cA, by rw [hseq]; exact hA⟩
      · have hseq : s = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact ⟨dB, cB, by rw [hseq]; exact hB⟩
    have hspan' : HasRankOneSpan A (n + n / 2 + k * n) :=
      hasRankOneSpan_of_equiv A P Q hP hQ hspan
    have hr : n + n / 2 + k * n = (m + 1) * n / 2 := by
      have h1 : (m + 1) * n = n + 2 * ((k + 1) * n) := by
        have : m + 1 = 1 + 2 * (k + 1) := by omega
        rw [this]; ring
      rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      ring
    rwa [← hr]

end Arxiv.Arxiv0805_3777
