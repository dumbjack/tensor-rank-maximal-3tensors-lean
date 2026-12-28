module

public import Mathlib
public import MaximalRank.Defs

/-!
# Maximal CP Rank of Complex 3×3×3 Tensors

Formal proof of `Arxiv.Arxiv0805_3777.isMaxRank_three`:
the maximal CP rank of a complex `3 × 3 × 3` tensor (`Holor ℂ [3, 3, 3]`) is `5`.

- **Lower bound (`≥ 5`)**: Explicit `3 × 3 × 3` tensor via Strassen's commutator rank inequality
  (`r ≥ 3 + rank([B₀⁻¹ A₁, B₀⁻¹ A₂]) / 2`).
- **Upper bound (`≤ 5`)**: Elementary simultaneous reduction and cubic-discriminant perturbation
  (Atkinson–Stephens 1979 / Sumi–Miyazaki–Sakata 2010).
-/

@[expose] public section

namespace Arxiv.Arxiv0805_3777

namespace TensorRankThreeProof

open Matrix Polynomial

/-! ### Section 1: Bridge between `Holor ℂ [3, 3, 3]` and 3×3 matrix triples -/

/-- Extract the `k`-th `3 × 3` slice of a `3 × 3 × 3` tensor. -/
def slice (T : Holor ℂ [3, 3, 3]) (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => T ⟨[i.val, j.val, k.val], by simp⟩

/-- Reconstruct a `3 × 3 × 3` tensor from three `3 × 3` slices. -/
def ofSlices (A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) : Holor ℂ [3, 3, 3] :=
  fun idx =>
    match idx with
    | ⟨[i, j, k], h⟩ =>
      A ⟨k, by simp at h; omega⟩ ⟨i, by simp at h; omega⟩ ⟨j, by simp at h; omega⟩

lemma slice_ofSlices (A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    slice (ofSlices A) = A := by
  funext k i j
  rfl

lemma ofSlices_slice (T : Holor ℂ [3, 3, 3]) :
    ofSlices (slice T) = T := by
  funext ⟨l, hl⟩
  match l, hl with
  | [i, j, k], hl => rfl

/-- A `3 × 3` matrix triple has triple-rank at most `r` if it is a sum of `r` rank-one triples. -/
def HasTripleRank (r : ℕ) (A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ (u v w : Fin r → Fin 3 → ℂ),
    ∀ k i j, A k i j = ∑ l : Fin r, w l k * u l i * v l j

lemma hasTripleRank_zero : HasTripleRank 0 (0 : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ _ => by simp⟩

lemma hasTripleRank_one (u v w : Fin 3 → ℂ) :
    HasTripleRank 1 (fun k i j => w k * u i * v j) :=
  ⟨fun _ => u, fun _ => v, fun _ => w, fun k i j => by simp⟩

lemma hasTripleRank_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (h : HasTripleRank r₁ A) : HasTripleRank r₂ A := by
  rcases h with ⟨u, v, w, hA⟩
  refine ⟨fun l => if hl : l.val < r₁ then u ⟨l.val, hl⟩ else 0,
          fun l => if hl : l.val < r₁ then v ⟨l.val, hl⟩ else 0,
          fun l => if hl : l.val < r₁ then w ⟨l.val, hl⟩ else 0, ?_⟩
  intro k i j
  rw [hA k i j]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin r₂ => l.val < r₁)]
  have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin r₂ => ¬ l.val < r₁),
      (if hl : l.val < r₁ then w ⟨l.val, hl⟩ else 0) k *
      (if hl : l.val < r₁ then u ⟨l.val, hl⟩ else 0) i *
      (if hl : l.val < r₁ then v ⟨l.val, hl⟩ else 0) j = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hnl : ¬ l.val < r₁ := (Finset.mem_filter.mp hl).2
    simp [hnl]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩) ?_ ?_ ?_ ?_
  · intro l _; exact Finset.mem_univ _
  · intro l₁ _ l₂ _ h12; exact Fin.ext (by simpa using congrArg Fin.val h12)
  · intro l _
    refine ⟨⟨l.val, lt_of_lt_of_le l.isLt hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, ?_⟩
    exact Fin.ext rfl
  · intro l hl
    have hlt : l.val < r₁ := (Finset.mem_filter.mp hl).2
    simp [hlt]

lemma hasTripleRank_add {r₁ r₂ : ℕ} {A B : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : HasTripleRank r₁ A) (hB : HasTripleRank r₂ B) :
    HasTripleRank (r₁ + r₂) (fun k => A k + B k) := by
  rcases hA with ⟨u₁, v₁, w₁, hA⟩
  rcases hB with ⟨u₂, v₂, w₂, hB⟩
  refine ⟨Fin.append u₁ u₂, Fin.append v₁ v₂, Fin.append w₁ w₂, ?_⟩
  intro k i j
  change A k i j + B k i j = _
  rw [hA k i j, hB k i j, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp [Fin.append_right]

lemma hasTripleRank_mul_left_right {r : ℕ} {A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (P Q : Matrix (Fin 3) (Fin 3) ℂ) (hA : HasTripleRank r A) :
    HasTripleRank r (fun k => P * A k * Q) := by
  rcases hA with ⟨u, v, w, hA⟩
  refine ⟨fun l => P.mulVec (u l), fun l => Qᵀ.mulVec (v l), w, ?_⟩
  intro k i j
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hA]
  calc ∑ x : Fin 3, (∑ y : Fin 3, P i y * ∑ l : Fin r, w l k * u l y * v l x) * Q x j
      = ∑ x : Fin 3, ∑ y : Fin 3, ∑ l : Fin r, P i y * (w l k * u l y * v l x) * Q x j := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ l : Fin r, ∑ x : Fin 3, ∑ y : Fin 3, P i y * (w l k * u l y * v l x) * Q x j := by
        calc ∑ x : Fin 3, ∑ y : Fin 3, ∑ l : Fin r, P i y * (w l k * u l y * v l x) * Q x j
            = ∑ x : Fin 3, ∑ l : Fin r, ∑ y : Fin 3, P i y * (w l k * u l y * v l x) * Q x j := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ l : Fin r, ∑ x : Fin 3, ∑ y : Fin 3, P i y * (w l k * u l y * v l x) * Q x j :=
              Finset.sum_comm
    _ = ∑ l : Fin r, w l k * (∑ y : Fin 3, P i y * u l y) * (∑ x : Fin 3, Q x j * v l x) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by ring

lemma hasTripleRank_slice_mix {r : ℕ} {A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hA : HasTripleRank r A) :
    HasTripleRank r (fun k => ∑ m : Fin 3, M k m • A m) := by
  rcases hA with ⟨u, v, w, hA⟩
  refine ⟨u, v, fun l => M.mulVec (w l), ?_⟩
  intro k i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hA]
  calc ∑ m : Fin 3, M k m * ∑ l : Fin r, w l m * u l i * v l j
      = ∑ m : Fin 3, ∑ l : Fin r, M k m * (w l m * u l i * v l j) := by
        refine Finset.sum_congr rfl fun m _ => Finset.mul_sum ..
    _ = ∑ l : Fin r, ∑ m : Fin 3, M k m * (w l m * u l i * v l j) := Finset.sum_comm
    _ = ∑ l : Fin r, (∑ m : Fin 3, M k m * w l m) * u l i * v l j := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring

lemma hasTripleRank_transpose {r : ℕ} {A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : HasTripleRank r A) :
    HasTripleRank r (fun k => (A k)ᵀ) := by
  rcases hA with ⟨u, v, w, hA⟩
  refine ⟨v, u, w, fun k i j => ?_⟩
  simp only [Matrix.transpose_apply, hA]
  refine Finset.sum_congr rfl fun l _ => by ring

lemma hasTripleRank_swap_slice_row {r : ℕ} {A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : HasTripleRank r A) :
    HasTripleRank r (fun k i j => A i k j) := by
  rcases hA with ⟨u, v, w, hA⟩
  refine ⟨w, v, u, fun k i j => ?_⟩
  dsimp only
  rw [hA i k j]
  refine Finset.sum_congr rfl fun l _ => by ring

lemma hasTripleRank_swap_slice_col {r : ℕ} {A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : HasTripleRank r A) :
    HasTripleRank r (fun k i j => A j i k) := by
  rcases hA with ⟨u, v, w, hA⟩
  refine ⟨u, w, v, fun k i j => ?_⟩
  dsimp only
  rw [hA j i k]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Convert a vector `u : Fin 3 → ℂ` to a 1D holor `Holor ℂ [3]`. -/
def vecToHolor (u : Fin 3 → ℂ) : Holor ℂ [3] :=
  fun idx => match idx with
    | ⟨[i], h⟩ => u ⟨i, by simp at h; exact h⟩

/-- A rank-one `3 × 3 × 3` holor built from three vectors. -/
def holorRankOne (u v w : Fin 3 → ℂ) : Holor ℂ [3, 3, 3] :=
  Holor.mul (vecToHolor u) (Holor.mul (vecToHolor v) (vecToHolor w))

lemma cprankMax1_holorRankOne (u v w : Fin 3 → ℂ) :
    Holor.CPRankMax1 (holorRankOne u v w) := by
  refine Holor.CPRankMax1.cons (vecToHolor u) (Holor.mul (vecToHolor v) (vecToHolor w)) ?_
  refine Holor.CPRankMax1.cons (vecToHolor v) (vecToHolor w) ?_
  exact Holor.CPRankMax1.cons (vecToHolor w) (fun _ => 1) (Holor.CPRankMax1.nil _) |> fun h => by
    have hmul : Holor.mul (vecToHolor w) (fun _ : HolorIndex [] => (1 : ℂ)) = vecToHolor w := by
      funext ⟨l, hl⟩
      match l, hl with
      | [k], hl => simp [Holor.mul, HolorIndex.take, vecToHolor]
    simpa [hmul] using h

lemma holorRankOne_eq_ofSlices (u v w : Fin 3 → ℂ) :
    holorRankOne u v w = ofSlices (fun k i j => w k * u i * v j) := by
  funext ⟨l, hl⟩
  match l, hl with
  | [i, j, k], hl =>
    simp only [holorRankOne, ofSlices, Holor.mul, HolorIndex.take, HolorIndex.drop, vecToHolor,
      List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero]
    ring

lemma cprank_le_of_hasTripleRank {r : ℕ} {A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : HasTripleRank r A) : (ofSlices A).cprank ≤ r := by
  classical
  rcases hA with ⟨u, v, w, hA⟩
  have hmax : ∀ (n : ℕ) (u' v' w' : Fin n → Fin 3 → ℂ),
      Holor.CPRankMax n (ofSlices (fun k i j => ∑ l : Fin n, w' l k * u' l i * v' l j)) := by
    intro n
    induction n with
    | zero =>
      intro _ _ _
      have h0 : ofSlices (fun _ _ _ => (0 : ℂ)) = 0 := by
        funext ⟨l, hl⟩; match l, hl with | [i, j, k], _ => rfl
      simpa [h0] using Holor.CPRankMax.zero (α := ℂ) (ds := [3, 3, 3])
    | succ n ih =>
      intro u' v' w'
      have hsplit : ofSlices (fun k i j => ∑ l : Fin (n + 1), w' l k * u' l i * v' l j) =
          holorRankOne (u' 0) (v' 0) (w' 0) +
          ofSlices (fun k i j => ∑ l : Fin n, w' l.succ k * u' l.succ i * v' l.succ j) := by
        rw [holorRankOne_eq_ofSlices]
        funext ⟨l, hl⟩
        match l, hl with
        | [i, j, k], hl =>
          change ∑ l : Fin (n + 1), _ =
            (ofSlices (fun k i j => w' 0 k * u' 0 i * v' 0 j) ⟨[i, j, k], hl⟩) +
            (ofSlices (fun k i j => ∑ l : Fin n, w' l.succ k * u' l.succ i * v' l.succ j) ⟨[i, j, k], hl⟩)
          simp [ofSlices, Fin.sum_univ_succ]
      rw [hsplit]
      exact Holor.CPRankMax.succ n _ _ (cprankMax1_holorRankOne (u' 0) (v' 0) (w' 0))
        (ih (u' ∘ Fin.succ) (v' ∘ Fin.succ) (w' ∘ Fin.succ))
  have hEq : ofSlices A = ofSlices (fun k i j => ∑ l : Fin r, w l k * u l i * v l j) := by
    congr 1; funext k i j; exact hA k i j
  rw [hEq]
  exact Nat.find_min' _ (hmax r u v w)

lemma hasTripleRank_of_cprankMax1 {T : Holor ℂ [3, 3, 3]} (h : Holor.CPRankMax1 T) :
    HasTripleRank 1 (slice T) := by
  cases h with
  | cons a y hy =>
    cases hy with
    | cons b z hz =>
      cases hz with
      | cons c u hu =>
        refine ⟨fun _ i => a ⟨[i.val], by simp⟩,
                fun _ j => b ⟨[j.val], by simp⟩,
                fun _ k => c ⟨[k.val], by simp⟩ * u ⟨[], by simp⟩, ?_⟩
        intro k i j
        simp only [slice, Holor.mul, HolorIndex.take, HolorIndex.drop,
          List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_zero,
          List.drop_succ_cons, List.drop_zero, Finset.univ_unique, Finset.sum_singleton]
        ring

lemma hasTripleRank_of_cprankMax {r : ℕ} {T : Holor ℂ [3, 3, 3]} (h : Holor.CPRankMax r T) :
    HasTripleRank r (slice T) := by
  suffices ∀ {ds : List ℕ} {n : ℕ} {X : Holor ℂ ds} (_ : Holor.CPRankMax n X)
      (hds : ds = [3, 3, 3]), HasTripleRank n (slice (hds ▸ X)) from this h rfl
  intro ds n X hX
  induction hX with
  | zero =>
    intro hds; subst hds
    exact hasTripleRank_zero
  | succ m x y hx hy ihy =>
    intro hds; subst hds
    have h1 := hasTripleRank_of_cprankMax1 hx
    have hsum := hasTripleRank_add h1 (ihy rfl)
    have hslice : slice (x + y) = fun k => slice x k + slice y k := by
      funext k i j; rfl
    rw [hslice]
    have hcomm : 1 + m = m + 1 := Nat.add_comm 1 m
    exact hcomm ▸ hsum

lemma hasTripleRank_of_cprank_le {r : ℕ} {T : Holor ℂ [3, 3, 3]} (h : T.cprank ≤ r) :
    HasTripleRank r (slice T) := by
  classical
  have hspec : Holor.CPRankMax T.cprank T :=
    Nat.find_spec (p := fun n => Holor.CPRankMax n T)
      (H := ⟨[3, 3, 3].prod, Holor.cprankMax_upper_bound T⟩)
  exact hasTripleRank_mono h (hasTripleRank_of_cprankMax hspec)

/-! ### Section 2: Lower bound (`∃ T : Holor ℂ [3, 3, 3], 5 ≤ T.cprank`) via Strassen's inequality -/

/-- Explicit `3 × 3` slices of a tensor of rank `≥ 5`. -/
def hardSlices : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  | 1 => !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  | 2 => !![0, 0, 0; 0, 1, 0; 0, 0, -1]

lemma hardSlices_comm_det :
    (hardSlices 1 * hardSlices 2 - hardSlices 2 * hardSlices 1).det = -2 := by
  simp [hardSlices, Matrix.det_fin_three]
  ring

lemma hardSlices_zero_det : (hardSlices 0).det = 1 := by
  simp [hardSlices, Matrix.det_fin_three]

lemma matrix_rank_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : (-M).rank = M.rank := by
  have hrange : LinearMap.range (-M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨-x, by simp [Matrix.mulVec_neg]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨-x, by simp [Matrix.mulVec_neg]⟩
  change Module.finrank ℂ (LinearMap.range (-M).mulVecLin) =
    Module.finrank ℂ (LinearMap.range M.mulVecLin)
  rw [hrange]

lemma matrix_rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  change (A + B).rank ≤ _ at hmono
  change _ + _ = A.rank + B.rank at hsup
  omega

/-- Strassen's commutator rank bound: if `I₃, B₁, B₂` are simultaneously represented by `U, V`
with `U * V = 1` and `r ≤ 4`, then `rank(B₁ B₂ - B₂ B₁) ≤ 2`. -/
lemma comm_det_eq_zero_of_uv_decomp {r : ℕ} (hr : r ≤ 4)
    (U : Matrix (Fin 3) (Fin r) ℂ) (V : Matrix (Fin r) (Fin 3) ℂ)
    (β γ : Fin r → ℂ) (hUV : U * V = 1) :
    (U * diagonal β * V * (U * diagonal γ * V) -
      U * diagonal γ * V * (U * diagonal β * V)).det = 0 := by
  set Q : Matrix (Fin r) (Fin r) ℂ := 1 - V * U
  have hcomm :
      U * diagonal β * V * (U * diagonal γ * V) -
        U * diagonal γ * V * (U * diagonal β * V) =
      U * (diagonal γ * Q * diagonal β - diagonal β * Q * diagonal γ) * V := by
    have hdiag : diagonal β * diagonal γ = diagonal γ * diagonal β := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext l; exact mul_comm _ _
    have hVU : V * U = 1 - Q := by simp [Q]
    calc U * diagonal β * V * (U * diagonal γ * V) -
            U * diagonal γ * V * (U * diagonal β * V)
        = U * (diagonal β * (V * U) * diagonal γ - diagonal γ * (V * U) * diagonal β) * V := by
          simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      _ = U * (diagonal β * (1 - Q) * diagonal γ - diagonal γ * (1 - Q) * diagonal β) * V := by
          rw [hVU]
      _ = U * (diagonal γ * Q * diagonal β - diagonal β * Q * diagonal γ) * V := by
          congr 1; congr 1
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hdiag]
          abel
  rw [hcomm]
  have hQ_ker : LinearMap.range V.mulVecLin ≤ LinearMap.ker Q.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    change (1 - V * U).mulVec (V.mulVec x) = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hUV,
      Matrix.mul_one, sub_self]
  have hV_inj : Function.Injective V.mulVecLin := by
    intro x y hxy
    have h1 := congrArg U.mulVec hxy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec] at h1
    exact h1
  have hrangeV : Module.finrank ℂ (LinearMap.range V.mulVecLin) = 3 := by
    rw [LinearMap.finrank_range_of_inj hV_inj]
    simp
  have hkerQ : 3 ≤ Module.finrank ℂ (LinearMap.ker Q.mulVecLin) := by
    rw [← hrangeV]
    exact Submodule.finrank_mono hQ_ker
  have hrankQ : Q.rank ≤ 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
    simp only [Module.finrank_pi, Fintype.card_fin] at hrn
    have : Q.rank = Module.finrank ℂ (LinearMap.range Q.mulVecLin) := rfl
    omega
  have hrank_comm :
      (U * (diagonal γ * Q * diagonal β - diagonal β * Q * diagonal γ) * V).rank ≤ 2 := by
    have h1 : (U * (diagonal γ * Q * diagonal β - diagonal β * Q * diagonal γ) * V).rank ≤
        (diagonal γ * Q * diagonal β - diagonal β * Q * diagonal γ).rank := by
      calc (U * (diagonal γ * Q * diagonal β - diagonal β * Q * diagonal γ) * V).rank
          ≤ (U * (diagonal γ * Q * diagonal β - diagonal β * Q * diagonal γ)).rank :=
            Matrix.rank_mul_le_left _ _
        _ ≤ (diagonal γ * Q * diagonal β - diagonal β * Q * diagonal γ).rank :=
            Matrix.rank_mul_le_right _ _
    have h2 : (diagonal γ * Q * diagonal β - diagonal β * Q * diagonal γ).rank ≤
        (diagonal γ * Q * diagonal β).rank + (diagonal β * Q * diagonal γ).rank := by
      rw [sub_eq_add_neg]
      calc (diagonal γ * Q * diagonal β + -(diagonal β * Q * diagonal γ)).rank
          ≤ (diagonal γ * Q * diagonal β).rank + (-(diagonal β * Q * diagonal γ)).rank :=
            matrix_rank_add_le _ _
        _ = (diagonal γ * Q * diagonal β).rank + (diagonal β * Q * diagonal γ).rank := by
            rw [matrix_rank_neg]
    have h3 : (diagonal γ * Q * diagonal β).rank ≤ Q.rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have h4 : (diagonal β * Q * diagonal γ).rank ≤ Q.rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    omega
  by_contra hdet
  have hfull : (U * (diagonal γ * Q * diagonal β - diagonal β * Q * diagonal γ) * V).rank = 3 := by
    set C := U * (diagonal γ * Q * diagonal β - diagonal β * Q * diagonal γ) * V
    have hinv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hdet)
    have hinj : Function.Injective C.mulVecLin := by
      intro x y hxy
      have h1 := congrArg C⁻¹.mulVec hxy
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h1
      exact h1
    change Module.finrank ℂ (LinearMap.range C.mulVecLin) = 3
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  omega

/-- Evaluating a matrix of polynomials commutes with `*` and `-`. -/
lemma poly_mat_eval_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ[X]) (t : ℂ) :
    ((M * N).map (Polynomial.eval t)) = M.map (Polynomial.eval t) * N.map (Polynomial.eval t) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  change Polynomial.evalRingHom t (∑ x, M i x * N x j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => by simp

lemma poly_mat_eval_sub {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ[X]) (t : ℂ) :
    ((M - N).map (Polynomial.eval t)) = M.map (Polynomial.eval t) - N.map (Polynomial.eval t) := by
  ext i j
  simp

lemma hardSlices_not_rank_le_four : ¬ HasTripleRank 4 hardSlices := by
  intro ⟨u, v, w, hA⟩
  let S : Finset (Fin 4) := Finset.univ.filter (fun l => w l ≠ 0)
  let r' := S.card
  have hr' : r' ≤ 4 := by
    calc r' = S.card := rfl
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ S
      _ = 4 := by simp
  let e : Fin r' ≃ S := (Fintype.equivFinOfCardEq (by simp [r'])).symm
  let u' : Fin r' → Fin 3 → ℂ := fun l => u (e l).1
  let v' : Fin r' → Fin 3 → ℂ := fun l => v (e l).1
  let w' : Fin r' → Fin 3 → ℂ := fun l => w (e l).1
  have hw'_ne : ∀ l : Fin r', w' l ≠ 0 := fun l => (Finset.mem_filter.mp (e l).2).2
  have hA' : ∀ k i j, hardSlices k i j = ∑ l : Fin r', w' l k * u' l i * v' l j := by
    intro k i j
    rw [hA k i j]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin 4 => w l ≠ 0)]
    have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => ¬ w l ≠ 0),
        w l k * u l i * v l j = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      have hwl : w l = 0 := not_not.mp (Finset.mem_filter.mp hl).2
      simp [hwl]
    rw [hzero, add_zero]
    rw [← Finset.sum_attach S]
    symm
    exact Equiv.sum_comp e (fun x : S => w x.1 k * u x.1 i * v x.1 j)
  let M : Matrix (Fin 3) (Fin 3) ℂ[X] :=
    fun i j => C (hardSlices 0 i j) + C (hardSlices 1 i j) * X + C (hardSlices 2 i j) * X ^ 2
  let C1 : Matrix (Fin 3) (Fin 3) ℂ[X] := (hardSlices 1).map C
  let C2 : Matrix (Fin 3) (Fin 3) ℂ[X] := (hardSlices 2).map C
  let P_det : ℂ[X] := M.det
  let P_comm : ℂ[X] := (M.adjugate * C1 * M.adjugate * C2 - M.adjugate * C2 * M.adjugate * C1).det
  let P_w : Fin r' → ℂ[X] := fun l =>
    C (w' l 0) + C (w' l 1) * X + C (w' l 2) * X ^ 2
  have hM_eval : ∀ t : ℂ, M.map (Polynomial.eval t) =
      hardSlices 0 + t • hardSlices 1 + (t ^ 2) • hardSlices 2 := by
    intro t; ext i j
    change Polynomial.eval t
      (C (hardSlices 0 i j) + C (hardSlices 1 i j) * X + C (hardSlices 2 i j) * X ^ 2) =
      hardSlices 0 i j + t * hardSlices 1 i j + t ^ 2 * hardSlices 2 i j
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    ring
  have hM_zero : M.map (Polynomial.eval 0) = hardSlices 0 := by
    rw [hM_eval 0]; simp
  have hP_det_zero : P_det.eval 0 = 1 := by
    have := RingHom.map_det (Polynomial.evalRingHom (0 : ℂ)) M
    change (M.det).eval 0 = (M.map (Polynomial.eval 0)).det at this
    rw [this, hM_zero, hardSlices_zero_det]
  have hP_det_ne : P_det ≠ 0 := by
    intro h; rw [h, Polynomial.eval_zero] at hP_det_zero; norm_num at hP_det_zero
  have hP_comm_zero : P_comm.eval 0 = -2 := by
    have h1 : P_comm.eval 0 =
        ((M.adjugate * C1 * M.adjugate * C2 - M.adjugate * C2 * M.adjugate * C1).map
          (Polynomial.eval 0)).det :=
      RingHom.map_det (Polynomial.evalRingHom (0 : ℂ))
        (M.adjugate * C1 * M.adjugate * C2 - M.adjugate * C2 * M.adjugate * C1)
    rw [h1]
    have hadj0 : M.adjugate.map (Polynomial.eval 0) = (hardSlices 0).adjugate := by
      have := RingHom.map_adjugate (Polynomial.evalRingHom (0 : ℂ)) M
      change M.adjugate.map (Polynomial.eval 0) = (M.map (Polynomial.eval 0)).adjugate at this
      rw [this, hM_zero]
    have hC1 : C1.map (Polynomial.eval 0) = hardSlices 1 := by
      ext i j; exact Polynomial.eval_C
    have hC2 : C2.map (Polynomial.eval 0) = hardSlices 2 := by
      ext i j; exact Polynomial.eval_C
    have hadj_id : (hardSlices 0).adjugate = 1 := by
      have h0 : hardSlices 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hardSlices]
      rw [h0, Matrix.adjugate_one]
    simp only [poly_mat_eval_sub, poly_mat_eval_mul, hadj0, hadj_id, hC1, hC2,
      Matrix.one_mul, Matrix.mul_one]
    exact hardSlices_comm_det
  have hP_comm_ne : P_comm ≠ 0 := by
    intro h; rw [h, Polynomial.eval_zero] at hP_comm_zero; norm_num at hP_comm_zero
  have hP_w_ne : ∀ l : Fin r', P_w l ≠ 0 := by
    intro l hzero
    apply hw'_ne l
    funext k
    have hc : ∀ m, (P_w l).coeff m = 0 := fun m => by rw [hzero]; simp
    fin_cases k
    · have := hc 0
      simpa [P_w, Polynomial.coeff_X, Polynomial.coeff_C] using this
    · have := hc 1
      simpa [P_w, Polynomial.coeff_X, Polynomial.coeff_C, pow_two] using this
    · have := hc 2
      simpa [P_w, Polynomial.coeff_X, Polynomial.coeff_C] using this
  let P_all : ℂ[X] := P_det * P_comm * ∏ l : Fin r', P_w l
  have hP_all_ne : P_all ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hP_det_ne hP_comm_ne) ?_
    exact Finset.prod_ne_zero_iff.mpr fun l _ => hP_w_ne l
  have hinf : ∃ t : ℂ, P_all.eval t ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : Set.univ ⊆ (P_all.roots.toFinset : Set ℂ) := by
      intro t _
      simp [Polynomial.mem_roots hP_all_ne, hall t]
    exact Set.infinite_univ ((Finset.finite_toSet _).subset hsub)
  rcases hinf with ⟨t, ht⟩
  simp only [P_all, Polynomial.eval_mul, Polynomial.eval_prod] at ht
  have ht_det : P_det.eval t ≠ 0 := fun h => ht (by simp [h])
  have ht_comm : P_comm.eval t ≠ 0 := fun h => ht (by simp [h])
  have ht_w : ∀ l : Fin r', (P_w l).eval t ≠ 0 := fun l h =>
    ht (by
      have : ∏ m : Fin r', (P_w m).eval t = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) h
      simp [this])
  set B₀ : Matrix (Fin 3) (Fin 3) ℂ := hardSlices 0 + t • hardSlices 1 + (t ^ 2) • hardSlices 2
  have hB₀_det : B₀.det ≠ 0 := by
    have := RingHom.map_det (Polynomial.evalRingHom t) M
    change P_det.eval t = (M.map (Polynomial.eval t)).det at this
    rw [hM_eval t] at this
    rwa [← this]
  have hB₀_inv_mul : B₀⁻¹ * B₀ = 1 := Matrix.nonsing_inv_mul B₀ (isUnit_iff_ne_zero.mpr hB₀_det)
  let α : Fin r' → ℂ := fun l => (P_w l).eval t
  let U : Matrix (Fin 3) (Fin r') ℂ := fun i l => α l * (B₀⁻¹.mulVec (u' l) i)
  let V : Matrix (Fin r') (Fin 3) ℂ := fun l j => v' l j
  let β : Fin r' → ℂ := fun l => (α l)⁻¹ * w' l 1
  let γ : Fin r' → ℂ := fun l => (α l)⁻¹ * w' l 2
  have hB₀_eq : ∀ i j, B₀ i j = ∑ l : Fin r', α l * u' l i * v' l j := by
    intro i j
    simp only [B₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA', α, P_w,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hUV : U * V = 1 := by
    rw [← hB₀_inv_mul]
    ext i j
    simp only [Matrix.mul_apply, U, V, Matrix.mulVec, dotProduct, hB₀_eq]
    calc ∑ l : Fin r', α l * (∑ m : Fin 3, B₀⁻¹ i m * u' l m) * v' l j
        = ∑ l : Fin r', ∑ m : Fin 3, B₀⁻¹ i m * (α l * u' l m * v' l j) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ m : Fin 3, ∑ l : Fin r', B₀⁻¹ i m * (α l * u' l m * v' l j) := Finset.sum_comm
      _ = ∑ m : Fin 3, B₀⁻¹ i m * ∑ l : Fin r', α l * u' l m * v' l j := by
          refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum ..).symm
  have hB1 : U * diagonal β * V = B₀⁻¹ * hardSlices 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [U, V, β, Matrix.mulVec, dotProduct, hA']
    calc ∑ l : Fin r', α l * (∑ m : Fin 3, B₀⁻¹ i m * u' l m) * ((α l)⁻¹ * w' l 1) * v' l j
        = ∑ l : Fin r', ∑ m : Fin 3, B₀⁻¹ i m * (w' l 1 * u' l m * v' l j) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          have hα : α l * (α l)⁻¹ = 1 := mul_inv_cancel₀ (ht_w l)
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by
            calc α l * (B₀⁻¹ i m * u' l m) * ((α l)⁻¹ * w' l 1) * v' l j
                = (α l * (α l)⁻¹) * (B₀⁻¹ i m * (w' l 1 * u' l m * v' l j)) := by ring
              _ = B₀⁻¹ i m * (w' l 1 * u' l m * v' l j) := by rw [hα, one_mul]
      _ = ∑ m : Fin 3, ∑ l : Fin r', B₀⁻¹ i m * (w' l 1 * u' l m * v' l j) := Finset.sum_comm
      _ = ∑ m : Fin 3, B₀⁻¹ i m * ∑ l : Fin r', w' l 1 * u' l m * v' l j := by
          refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum ..).symm
  have hB2 : U * diagonal γ * V = B₀⁻¹ * hardSlices 2 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [U, V, γ, Matrix.mulVec, dotProduct, hA']
    calc ∑ l : Fin r', α l * (∑ m : Fin 3, B₀⁻¹ i m * u' l m) * ((α l)⁻¹ * w' l 2) * v' l j
        = ∑ l : Fin r', ∑ m : Fin 3, B₀⁻¹ i m * (w' l 2 * u' l m * v' l j) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          have hα : α l * (α l)⁻¹ = 1 := mul_inv_cancel₀ (ht_w l)
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by
            calc α l * (B₀⁻¹ i m * u' l m) * ((α l)⁻¹ * w' l 2) * v' l j
                = (α l * (α l)⁻¹) * (B₀⁻¹ i m * (w' l 2 * u' l m * v' l j)) := by ring
              _ = B₀⁻¹ i m * (w' l 2 * u' l m * v' l j) := by rw [hα, one_mul]
      _ = ∑ m : Fin 3, ∑ l : Fin r', B₀⁻¹ i m * (w' l 2 * u' l m * v' l j) := Finset.sum_comm
      _ = ∑ m : Fin 3, B₀⁻¹ i m * ∑ l : Fin r', w' l 2 * u' l m * v' l j := by
          refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum ..).symm
  have hdet0 := comm_det_eq_zero_of_uv_decomp hr' U V β γ hUV
  rw [hB1, hB2] at hdet0
  have hcomm_ne : (B₀⁻¹ * hardSlices 1 * (B₀⁻¹ * hardSlices 2) -
      B₀⁻¹ * hardSlices 2 * (B₀⁻¹ * hardSlices 1)).det ≠ 0 := by
    have hinv_eq : B₀⁻¹ = B₀.det⁻¹ • B₀.adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have h1 : P_comm.eval t =
        ((M.adjugate * C1 * M.adjugate * C2 - M.adjugate * C2 * M.adjugate * C1).map
          (Polynomial.eval t)).det :=
      RingHom.map_det (Polynomial.evalRingHom t)
        (M.adjugate * C1 * M.adjugate * C2 - M.adjugate * C2 * M.adjugate * C1)
    have hadjt : M.adjugate.map (Polynomial.eval t) = B₀.adjugate := by
      have := RingHom.map_adjugate (Polynomial.evalRingHom t) M
      change M.adjugate.map (Polynomial.eval t) = (M.map (Polynomial.eval t)).adjugate at this
      rw [this, hM_eval t]
    have hC1t : C1.map (Polynomial.eval t) = hardSlices 1 := by
      ext i j; exact Polynomial.eval_C
    have hC2t : C2.map (Polynomial.eval t) = hardSlices 2 := by
      ext i j; exact Polynomial.eval_C
    simp only [poly_mat_eval_sub, poly_mat_eval_mul, hadjt, hC1t, hC2t] at h1
    have hadj_comm_ne :
        (B₀.adjugate * hardSlices 1 * B₀.adjugate * hardSlices 2 -
          B₀.adjugate * hardSlices 2 * B₀.adjugate * hardSlices 1).det ≠ 0 := by
      rwa [← h1]
    have hscale :
        B₀⁻¹ * hardSlices 1 * (B₀⁻¹ * hardSlices 2) -
          B₀⁻¹ * hardSlices 2 * (B₀⁻¹ * hardSlices 1) =
        (B₀.det⁻¹ * B₀.det⁻¹) •
          (B₀.adjugate * hardSlices 1 * B₀.adjugate * hardSlices 2 -
            B₀.adjugate * hardSlices 2 * B₀.adjugate * hardSlices 1) := by
      rw [hinv_eq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, Matrix.mul_assoc]
    rw [hscale, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (inv_ne_zero hB₀_det) (inv_ne_zero hB₀_det)))
      hadj_comm_ne
  exact hcomm_ne hdet0

theorem exists_cprank_ge_five : ∃ T : Holor ℂ [3, 3, 3], 5 ≤ T.cprank := by
  refine ⟨ofSlices hardSlices, ?_⟩
  by_contra hlt
  have hle : (ofSlices hardSlices).cprank ≤ 4 := by omega
  have htr := hasTripleRank_of_cprank_le hle
  rw [slice_ofSlices] at htr
  exact hardSlices_not_rank_le_four htr

/-! ### Section 3: Upper bound (`∀ T : Holor ℂ [3, 3, 3], T.cprank ≤ 5`) -/

/-- Canonical diagonal rank-`r` matrix of size `3 × 3`. -/
def diagRank (r : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => if i = j ∧ i.val < r then 1 else 0

lemma exists_diag_rank_form (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ∃ (P Q : Matrix (Fin 3) (Fin 3) ℂ) (r : ℕ),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ r ≤ 3 ∧ P * M * Q = diagRank r := by
  classical
  let f : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := M.mulVecLin
  let r := Module.finrank ℂ (LinearMap.range f)
  have hr : r ≤ 3 := by
    calc r ≤ Module.finrank ℂ (Fin 3 → ℂ) := Submodule.finrank_le _
      _ = 3 := by simp
  -- Pick a basis of `ker f` and a complement `W` in `Fin 3 → ℂ`.
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hW_fin : Module.finrank ℂ W = r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    have h2 := LinearMap.finrank_range_add_finrank_ker f
    omega
  have hker_fin : Module.finrank ℂ (LinearMap.ker f) = 3 - r := by
    have h2 := LinearMap.finrank_range_add_finrank_ker f
    simp only [Module.finrank_pi, Fintype.card_fin] at h2
    omega
  let bW : Module.Basis (Fin r) ℂ W := Module.finBasisOfFinrankEq ℂ W hW_fin
  let bK : Module.Basis (Fin (3 - r)) ℂ (LinearMap.ker f) :=
    Module.finBasisOfFinrankEq ℂ (LinearMap.ker f) hker_fin
  -- Assemble a basis `v : Fin 3 → (Fin 3 → ℂ)` where first `r` are in `W` and last `3 - r` in `ker f`.
  let v : Fin 3 → (Fin 3 → ℂ) := fun j =>
    if hj : j.val < r then (bW ⟨j.val, hj⟩ : Fin 3 → ℂ)
    else (bK ⟨j.val - r, by omega⟩ : Fin 3 → ℂ)
  have hv_linind : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ j : Fin 3, c j • v j =
        (∑ j : Fin r, c ⟨j.val, by omega⟩ • (bW j : Fin 3 → ℂ)) +
        (∑ j : Fin (3 - r), c ⟨j.val + r, by omega⟩ • (bK j : Fin 3 → ℂ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 3 => j.val < r)]
      congr 1
      · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro j _
          exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
        · intro j hj
          have hlt : j.val < r := (Finset.mem_filter.mp hj).2
          simp [v, hlt]
      · refine Finset.sum_bij (fun j hj => ⟨j.val - r, by
            have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha' : ¬ a.val < r := (Finset.mem_filter.mp ha).2
          have hb' : ¬ b.val < r := (Finset.mem_filter.mp hb).2
          have hval : a.val - r = b.val - r := congrArg Fin.val hab
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨j.val + r, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩
        · intro j hj
          have hnl : ¬ j.val < r := (Finset.mem_filter.mp hj).2
          have heq : j.val - r + r = j.val := by omega
          simp [v, hnl, heq]
    rw [hsplit] at hc
    set xW : Fin 3 → ℂ := ∑ j : Fin r, c ⟨j.val, by omega⟩ • (bW j : Fin 3 → ℂ)
    set xK : Fin 3 → ℂ := ∑ j : Fin (3 - r), c ⟨j.val + r, by omega⟩ • (bK j : Fin 3 → ℂ)
    have hxW_mem : xW ∈ W := Submodule.sum_mem W fun j _ => Submodule.smul_mem W _ (bW j).2
    have hxK_mem : xK ∈ LinearMap.ker f :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bK j).2
    have hxW_eq : xW = -xK := eq_neg_of_add_eq_zero_left hc
    have hxW_ker : xW ∈ LinearMap.ker f := by
      rw [hxW_eq]; exact Submodule.neg_mem _ hxK_mem
    have hxW0 : xW = 0 := by
      have : xW ∈ LinearMap.ker f ⊓ W := ⟨hxW_ker, hxW_mem⟩
      rw [hW.inf_eq_bot] at this
      exact this
    have hxK0 : xK = 0 := by rw [hxW0, zero_add] at hc; exact hc
    intro j
    by_cases hj : j.val < r
    · have h0 : (∑ i : Fin r, c ⟨i.val, by omega⟩ • bW i : W) = 0 := by
        apply Subtype.ext
        simpa [xW, Submodule.coe_sum] using hxW0
      have := (Fintype.linearIndependent_iff.mp bW.linearIndependent)
        (fun i => c ⟨i.val, by omega⟩) h0 ⟨j.val, hj⟩
      simpa using this
    · have h0 : (∑ i : Fin (3 - r), c ⟨i.val + r, by omega⟩ • bK i : LinearMap.ker f) = 0 := by
        apply Subtype.ext
        simpa [xK, Submodule.coe_sum] using hxK0
      have := (Fintype.linearIndependent_iff.mp bK.linearIndependent)
        (fun i => c ⟨i.val + r, by omega⟩) h0 ⟨j.val - r, by omega⟩
      have heq : (⟨j.val - r + r, by omega⟩ : Fin 3) = j := Fin.ext (by dsimp; omega)
      simpa [heq] using this
  -- Also `f ∘ bW` is linearly independent in `range f`, hence extends to a basis `w` of `Fin 3 → ℂ`.
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range f)
  have hU_fin : Module.finrank ℂ U = 3 - r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hU
    simp only [Module.finrank_pi, Fintype.card_fin] at h1
    omega
  let bU : Module.Basis (Fin (3 - r)) ℂ U := Module.finBasisOfFinrankEq ℂ U hU_fin
  let w : Fin 3 → (Fin 3 → ℂ) := fun j =>
    if hj : j.val < r then f (bW ⟨j.val, hj⟩)
    else (bU ⟨j.val - r, by omega⟩ : Fin 3 → ℂ)
  have hw_linind : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ j : Fin 3, c j • w j =
        (∑ j : Fin r, c ⟨j.val, by omega⟩ • f (bW j)) +
        (∑ j : Fin (3 - r), c ⟨j.val + r, by omega⟩ • (bU j : Fin 3 → ℂ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 3 => j.val < r)]
      congr 1
      · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro j _
          exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
        · intro j hj
          have hlt : j.val < r := (Finset.mem_filter.mp hj).2
          simp [w, hlt]
      · refine Finset.sum_bij (fun j hj => ⟨j.val - r, by
            have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha' : ¬ a.val < r := (Finset.mem_filter.mp ha).2
          have hb' : ¬ b.val < r := (Finset.mem_filter.mp hb).2
          have hval : a.val - r = b.val - r := congrArg Fin.val hab
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨j.val + r, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩
        · intro j hj
          have hnl : ¬ j.val < r := (Finset.mem_filter.mp hj).2
          have heq : j.val - r + r = j.val := by omega
          simp [w, hnl, heq]
    rw [hsplit] at hc
    set yR : Fin 3 → ℂ := ∑ j : Fin r, c ⟨j.val, by omega⟩ • f (bW j)
    set yU : Fin 3 → ℂ := ∑ j : Fin (3 - r), c ⟨j.val + r, by omega⟩ • (bU j : Fin 3 → ℂ)
    have hyR_mem : yR ∈ LinearMap.range f :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨(bW j : Fin 3 → ℂ), rfl⟩
    have hyU_mem : yU ∈ U := Submodule.sum_mem U fun j _ => Submodule.smul_mem U _ (bU j).2
    have hyR_U : yR ∈ U := by
      rw [eq_neg_of_add_eq_zero_left hc]; exact Submodule.neg_mem U hyU_mem
    have hyR0 : yR = 0 := by
      have : yR ∈ LinearMap.range f ⊓ U := ⟨hyR_mem, hyR_U⟩
      rw [hU.inf_eq_bot] at this
      exact this
    have hyU0 : yU = 0 := by rw [hyR0, zero_add] at hc; exact hc
    intro j
    by_cases hj : j.val < r
    · have hf0 : f (∑ i : Fin r, c ⟨i.val, by omega⟩ • (bW i : Fin 3 → ℂ)) = 0 := by
        rw [map_sum]
        simpa [yR] using hyR0
      have hmemW : (∑ i : Fin r, c ⟨i.val, by omega⟩ • (bW i : Fin 3 → ℂ)) ∈ W :=
        Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (bW i).2
      have hsum0 : (∑ i : Fin r, c ⟨i.val, by omega⟩ • (bW i : Fin 3 → ℂ)) = 0 := by
        have : (∑ i : Fin r, c ⟨i.val, by omega⟩ • (bW i : Fin 3 → ℂ)) ∈ LinearMap.ker f ⊓ W :=
          ⟨LinearMap.mem_ker.mpr hf0, hmemW⟩
        rw [hW.inf_eq_bot] at this
        exact this
      have h0 : (∑ i : Fin r, c ⟨i.val, by omega⟩ • bW i : W) = 0 := by
        apply Subtype.ext; simpa [Submodule.coe_sum] using hsum0
      have := (Fintype.linearIndependent_iff.mp bW.linearIndependent)
        (fun i => c ⟨i.val, by omega⟩) h0 ⟨j.val, hj⟩
      simpa using this
    · have h0 : (∑ i : Fin (3 - r), c ⟨i.val + r, by omega⟩ • bU i : U) = 0 := by
        apply Subtype.ext; simpa [yU, Submodule.coe_sum] using hyU0
      have := (Fintype.linearIndependent_iff.mp bU.linearIndependent)
        (fun i => c ⟨i.val + r, by omega⟩) h0 ⟨j.val - r, by omega⟩
      have heq : (⟨j.val - r + r, by omega⟩ : Fin 3) = j := Fin.ext (by dsimp; omega)
      simpa [heq] using this
  -- Build `Q` (columns `v`) and `W_mat` (columns `w`), so `M * Q = W_mat * diagRank r`.
  let Q : Matrix (Fin 3) (Fin 3) ℂ := fun i j => v j i
  let W_mat : Matrix (Fin 3) (Fin 3) ℂ := fun i j => w j i
  have hQ_det : Q.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hQc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ j : Fin 3, c j • v j = 0 := by
      ext i
      have hi := congrFun hQc i
      simp only [Matrix.mulVec, dotProduct, Q, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hv_linind c hsum))
  have hW_det : W_mat.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hWc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ j : Fin 3, c j • w j = 0 := by
      ext i
      have hi := congrFun hWc i
      simp only [Matrix.mulVec, dotProduct, W_mat, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hw_linind c hsum))
  have hMQ : M * Q = W_mat * diagRank r := by
    ext i j
    have hcol : (M * Q) i j = f (v j) i := by
      rw [Matrix.mul_apply]
      simp [Q, f, Matrix.mulVec, dotProduct]
    rw [hcol]
    by_cases hj : j.val < r
    · have h1 : f (v j) = w j := by simp [v, w, hj]
      rw [h1, Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [diagRank, hj, W_mat]
      · intro k _ hkj; simp [diagRank, hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · have h1 : f (v j) = 0 := by
        simp only [v, hj, ↓reduceDIte]
        exact LinearMap.mem_ker.mp (bK ⟨j.val - r, by omega⟩).2
      rw [h1, Pi.zero_apply]
      symm
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hkj : k = j
      · subst hkj; simp [diagRank, hj]
      · simp [diagRank, hkj]
  refine ⟨W_mat⁻¹, Q, r, ?_, hQ_det, hr, ?_⟩
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hW_det
  · rw [Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul W_mat (isUnit_iff_ne_zero.mpr hW_det), Matrix.one_mul]

/-- A single `3 × 3` matrix (in slice 0) has triple rank at most `3`. -/
lemma hasTripleRank_single (M : Matrix (Fin 3) (Fin 3) ℂ) :
    HasTripleRank 3 ![M, 0, 0] := by
  refine ⟨fun l i => M i l, fun l j => if j = l then 1 else 0,
          fun _ k => if k = 0 then 1 else 0, ?_⟩
  intro k i j
  fin_cases k <;> simp

/-- Any three diagonal `3 × 3` matrices have triple rank at most `3`. -/
lemma hasTripleRank_diag_three (d₀ d₁ d₂ : Fin 3 → ℂ) :
    HasTripleRank 3 ![diagonal d₀, diagonal d₁, diagonal d₂] := by
  refine ⟨fun l i => if i = l then 1 else 0, fun l j => if j = l then 1 else 0,
          fun l k => match k with | 0 => d₀ l | 1 => d₁ l | 2 => d₂ l, ?_⟩
  intro k i j
  fin_cases k <;> by_cases hij : i = j <;> simp [hij, Matrix.diagonal]

/-- Three diagonal `3 × 3` matrices with zero `(2, 2)` entry have triple rank at most `2`. -/
lemma hasTripleRank_diag_two (d₀ d₁ d₂ : Fin 3 → ℂ)
    (h0 : d₀ 2 = 0) (h1 : d₁ 2 = 0) (h2 : d₂ 2 = 0) :
    HasTripleRank 2 ![diagonal d₀, diagonal d₁, diagonal d₂] := by
  refine ⟨fun l i => if i.val = l.val then 1 else 0,
          fun l j => if j.val = l.val then 1 else 0,
          fun l k => match k with | 0 => d₀ ⟨l.val, by omega⟩
                                  | 1 => d₁ ⟨l.val, by omega⟩
                                  | 2 => d₂ ⟨l.val, by omega⟩, ?_⟩
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, h0, h1, h2]

lemma det_smul_one_sub_eq_eval_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    (t • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = M.charpoly.eval t := by
  rw [Matrix.eval_charpoly]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- A `3 × 3` matrix with `3` distinct roots in its characteristic polynomial is diagonalizable. -/
lemma exists_diag_of_three_distinct_roots (M : Matrix (Fin 3) (Fin 3) ℂ)
    (r₀ r₁ r₂ : ℂ) (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (hchar : M.charpoly = (X - C r₀) * (X - C r₁) * (X - C r₂)) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℂ, P.det ≠ 0 ∧ M * P = P * diagonal ![r₀, r₁, r₂] := by
  let rs : Fin 3 → ℂ := ![r₀, r₁, r₂]
  have hrs_inj : Function.Injective rs := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [rs] at hab ⊢
    · exact absurd hab h01
    · exact absurd hab h02
    · exact absurd hab.symm h01
    · exact absurd hab h12
    · exact absurd hab.symm h02
    · exact absurd hab.symm h12
  have heig : ∀ k : Fin 3, ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ M.mulVec v = rs k • v := by
    intro k
    have hroot : M.charpoly.eval (rs k) = 0 := by
      rw [hchar]; fin_cases k <;> simp [rs]
    have hdet0 : (rs k • (1 : Matrix (Fin 3) (Fin 3) ℂ) - M).det = 0 := by
      rw [det_smul_one_sub_eq_eval_charpoly]
      exact hroot
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    refine ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
    exact hv0.symm
  choose v hv_ne hv_eig using heig
  have hv_linind : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Apply `(M - r_a I)(M - r_b I)` to isolate each `c_k`.
    have hmul : ∀ (a : ℂ) (k : Fin 3), (M - a • 1).mulVec (v k) = (rs k - a) • v k := by
      intro a k
      rw [Matrix.sub_mulVec, hv_eig k, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
    have happly : ∀ (a b : ℂ),
        ∑ k : Fin 3, (c k * ((rs k - a) * (rs k - b))) • v k = 0 := by
      intro a b
      have h1 : (M - a • 1).mulVec ((M - b • 1).mulVec (∑ k : Fin 3, c k • v k)) = 0 := by
        rw [hc, Matrix.mulVec_zero, Matrix.mulVec_zero]
      have h2 : (M - b • 1).mulVec (∑ k : Fin 3, c k • v k) =
          ∑ k : Fin 3, (c k * (rs k - b)) • v k := by
        change (M - b • 1).mulVecLin (∑ k : Fin 3, c k • v k) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul]
        change c k • (M - b • 1).mulVec (v k) = _
        rw [hmul b k, smul_smul]
      rw [h2] at h1
      have h3 : (M - a • 1).mulVec (∑ k : Fin 3, (c k * (rs k - b)) • v k) =
          ∑ k : Fin 3, (c k * ((rs k - a) * (rs k - b))) • v k := by
        change (M - a • 1).mulVecLin (∑ k : Fin 3, (c k * (rs k - b)) • v k) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul]
        change (c k * (rs k - b)) • (M - a • 1).mulVec (v k) = _
        rw [hmul a k, smul_smul]
        congr 1; ring
      rwa [h3] at h1
    intro k
    fin_cases k
    · have h0 := happly r₁ r₂
      simp [Fin.sum_univ_three, rs] at h0
      rcases h0 with (hc0 | h | h) | hv0
      · exact hc0
      · exact absurd (sub_eq_zero.mp h) h01
      · exact absurd (sub_eq_zero.mp h) h02
      · exact absurd hv0 (hv_ne 0)
    · have h1 := happly r₀ r₂
      simp [Fin.sum_univ_three, rs] at h1
      rcases h1 with (hc1 | h | h) | hv0
      · exact hc1
      · exact absurd (sub_eq_zero.mp h).symm h01
      · exact absurd (sub_eq_zero.mp h) h12
      · exact absurd hv0 (hv_ne 1)
    · have h2 := happly r₀ r₁
      simp [Fin.sum_univ_three, rs] at h2
      rcases h2 with (hc2 | h | h) | hv0
      · exact hc2
      · exact absurd (sub_eq_zero.mp h).symm h02
      · exact absurd (sub_eq_zero.mp h).symm h12
      · exact absurd hv0 (hv_ne 2)
  let P : Matrix (Fin 3) (Fin 3) ℂ := fun i j => v j i
  have hP_det : P.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hPc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ j : Fin 3, c j • v j = 0 := by
      ext i
      have hi := congrFun hPc i
      simp only [Matrix.mulVec, dotProduct, P, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hv_linind c hsum))
  refine ⟨P, hP_det, ?_⟩
  ext i j
  have h1 : (M * P) i j = M.mulVec (v j) i := by
    rw [Matrix.mul_apply]
    simp [P, Matrix.mulVec, dotProduct]
  rw [h1, hv_eig j, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  simp [P, rs, mul_comm]

/-- If `B₀` is invertible and `B₀⁻¹ * B₁` has 3 distinct eigenvalues, then `![B₀, B₁, 0]` has rank ≤ 3. -/
lemma hasTripleRank_three_of_distinct_eigs (B₀ B₁ : Matrix (Fin 3) (Fin 3) ℂ)
    (hB₀ : B₀.det ≠ 0) (r₀ r₁ r₂ : ℂ) (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (hchar : (B₀⁻¹ * B₁).charpoly = (X - C r₀) * (X - C r₁) * (X - C r₂)) :
    HasTripleRank 3 ![B₀, B₁, 0] := by
  obtain ⟨P, hP_det, hMP⟩ := exists_diag_of_three_distinct_roots (B₀⁻¹ * B₁) r₀ r₁ r₂ h01 h02 h12 hchar
  have hB₀_mul : B₀ * B₀⁻¹ = 1 := Matrix.mul_nonsing_inv B₀ (isUnit_iff_ne_zero.mpr hB₀)
  have hP_mul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det)
  have hdiag := hasTripleRank_diag_three (fun _ => 1) ![r₀, r₁, r₂] 0
  have hmix := hasTripleRank_mul_left_right (B₀ * P) P⁻¹ hdiag
  have heq : (fun k : Fin 3 => (B₀ * P) * ![diagonal (fun _ => 1), diagonal ![r₀, r₁, r₂], diagonal 0] k * P⁻¹) =
      ![B₀, B₁, 0] := by
    funext k
    fin_cases k
    · change B₀ * P * diagonal (fun _ => 1) * P⁻¹ = B₀
      simp only [diagonal_one, Matrix.mul_one, Matrix.mul_assoc, hP_mul]
    · change B₀ * P * diagonal ![r₀, r₁, r₂] * P⁻¹ = B₁
      calc B₀ * P * diagonal ![r₀, r₁, r₂] * P⁻¹
          = B₀ * (P * diagonal ![r₀, r₁, r₂]) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = B₀ * ((B₀⁻¹ * B₁) * P) * P⁻¹ := by rw [← hMP]
        _ = (B₀ * B₀⁻¹) * B₁ * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
        _ = B₁ := by rw [hB₀_mul, hP_mul, Matrix.one_mul, Matrix.mul_one]
    · simp
  rwa [heq] at hmix

/-- Cubic discriminant of a monic cubic `X³ + a₂ X² + a₁ X + a₀`. -/
def cubicDisc {R : Type*} [CommRing R] (a₂ a₁ a₀ : R) : R :=
  a₂ ^ 2 * a₁ ^ 2 - 4 * a₁ ^ 3 - 4 * a₂ ^ 3 * a₀ - 27 * a₀ ^ 2 + 18 * a₂ * a₁ * a₀

lemma cubicDisc_of_roots (r₀ r₁ r₂ : ℂ) :
    let p : ℂ[X] := (X - C r₀) * (X - C r₁) * (X - C r₂)
    cubicDisc (p.coeff 2) (p.coeff 1) (p.coeff 0) =
      (r₀ - r₁) ^ 2 * (r₁ - r₂) ^ 2 * (r₂ - r₀) ^ 2 := by
  intro p
  have hp : p = X ^ 3 + C (-(r₀ + r₁ + r₂)) * X ^ 2 +
      C (r₀ * r₁ + r₁ * r₂ + r₂ * r₀) * X + C (-(r₀ * r₁ * r₂)) := by
    simp only [p, map_neg, map_add, map_mul]
    ring
  have hc2 : p.coeff 2 = -(r₀ + r₁ + r₂) := by
    rw [hp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc1 : p.coeff 1 = r₀ * r₁ + r₁ * r₂ + r₂ * r₀ := by
    rw [hp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc0 : p.coeff 0 = -(r₀ * r₁ * r₂) := by
    rw [hp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  rw [hc2, hc1, hc0, cubicDisc]
  ring

lemma exists_distinct_roots_of_cubicDisc_ne_zero (p : ℂ[X]) (hmon : p.Monic)
    (hdeg : p.natDegree = 3)
    (hdisc : cubicDisc (p.coeff 2) (p.coeff 1) (p.coeff 0) ≠ 0) :
    ∃ r₀ r₁ r₂ : ℂ, r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧
      p = (X - C r₀) * (X - C r₁) * (X - C r₂) := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, hdeg]
  have hprod : (p.roots.map fun a => X - C a).prod = p := by
    have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hcard, hdeg])
    exact this
  obtain ⟨l, hl⟩ := Quotient.exists_rep p.roots
  change (l : Multiset ℂ) = p.roots at hl
  have hlen : l.length = 3 := by
    have : (l : Multiset ℂ).card = 3 := by rwa [hl]
    simpa using this
  rcases List.length_eq_three.mp hlen with ⟨r₀, r₁, r₂, rfl⟩
  have hroots : p.roots = {r₀, r₁, r₂} := by
    rw [← hl]; rfl
  have hp_eq : p = (X - C r₀) * (X - C r₁) * (X - C r₂) := by
    rw [← hprod, hroots]
    simp [mul_assoc]
  rw [hp_eq] at hdisc
  rw [cubicDisc_of_roots] at hdisc
  have h01 : r₀ ≠ r₁ := fun h => hdisc (by simp [h])
  have h12 : r₁ ≠ r₂ := fun h => hdisc (by simp [h])
  have h20 : r₂ ≠ r₀ := fun h => hdisc (by simp [h])
  exact ⟨r₀, r₁, r₂, h01, h20.symm, h12, hp_eq⟩

/-- Scaling a `3 × 3` matrix by `c ≠ 0` scales its characteristic polynomial roots by `c`. -/
lemma charpoly_smul_of_roots (M : Matrix (Fin 3) (Fin 3) ℂ) (c r₀ r₁ r₂ : ℂ)
    (hchar : M.charpoly = (X - C r₀) * (X - C r₁) * (X - C r₂)) :
    (c • M).charpoly = (X - C (c * r₀)) * (X - C (c * r₁)) * (X - C (c * r₂)) := by
  -- Evaluate both sides at all `z : ℂ` using `det_smul_one_sub_eq_eval_charpoly`.
  have heval : ∀ z : ℂ, (c • M).charpoly.eval z =
      ((X - C (c * r₀)) * (X - C (c * r₁)) * (X - C (c * r₂))).eval z := by
    intro z
    rw [← det_smul_one_sub_eq_eval_charpoly]
    by_cases hc : c = 0
    · subst hc
      simp only [zero_smul, sub_zero, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
        zero_mul, map_zero, Polynomial.eval_mul, Polynomial.eval_X]
      ring
    · have h1 : z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - c • M =
          c • ((c⁻¹ * z) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - M) := by
        rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hc]
      rw [h1, Matrix.det_smul, Fintype.card_fin, det_smul_one_sub_eq_eval_charpoly, hchar]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hc' : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
      calc c ^ 3 * ((c⁻¹ * z - r₀) * (c⁻¹ * z - r₁) * (c⁻¹ * z - r₂))
          = (c * (c⁻¹ * z - r₀)) * (c * (c⁻¹ * z - r₁)) * (c * (c⁻¹ * z - r₂)) := by ring
        _ = (z - c * r₀) * (z - c * r₁) * (z - c * r₂) := by
          have : c * (c⁻¹ * z) = z := by rw [← mul_assoc, hc', one_mul]
          simp only [mul_sub, this]
  apply Polynomial.funext
  exact heval

/-- Unified cubic-discriminant perturbation lemma: if a polynomial family of matrix pairs
`(M₀(s), M₁(s))` has `M₀(0)` invertible and `M₀(0)⁻¹ M₁(0)` with 3 distinct eigenvalues,
then for some `s ≠ 0`, `![M₀(s), M₁(s), 0]` has triple rank at most `3`. -/
lemma exists_perturbation_rank_three
    (M₀ M₁ : Matrix (Fin 3) (Fin 3) ℂ[X])
    (r₀ r₁ r₂ : ℂ) (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (hdet0 : (M₀.map (Polynomial.eval 0)).det ≠ 0)
    (hchar0 : ((M₀.map (Polynomial.eval 0))⁻¹ * (M₁.map (Polynomial.eval 0))).charpoly =
      (X - C r₀) * (X - C r₁) * (X - C r₂)) :
    ∃ s : ℂ, s ≠ 0 ∧ HasTripleRank 3 ![M₀.map (Polynomial.eval s), M₁.map (Polynomial.eval s), 0] := by
  let p_det : ℂ[X] := M₀.det
  let A : Matrix (Fin 3) (Fin 3) ℂ[X] := M₀.adjugate * M₁
  let cp : (ℂ[X])[X] := A.charpoly
  let p_disc : ℂ[X] := cubicDisc (cp.coeff 2) (cp.coeff 1) (cp.coeff 0)
  have hp_det_eval : ∀ s : ℂ, p_det.eval s = (M₀.map (Polynomial.eval s)).det := by
    intro s
    exact RingHom.map_det (Polynomial.evalRingHom s) M₀
  have hA_eval : ∀ s : ℂ, A.map (Polynomial.eval s) =
      (M₀.map (Polynomial.eval s)).adjugate * (M₁.map (Polynomial.eval s)) := by
    intro s
    rw [poly_mat_eval_mul]
    congr 1
    exact RingHom.map_adjugate (Polynomial.evalRingHom s) M₀
  have hcp_eval : ∀ s : ℂ, cp.map (Polynomial.evalRingHom s) = (A.map (Polynomial.eval s)).charpoly := by
    intro s
    exact (Matrix.charpoly_map A (Polynomial.evalRingHom s)).symm
  have hp_disc_eval : ∀ s : ℂ, p_disc.eval s =
      cubicDisc (((A.map (Polynomial.eval s)).charpoly).coeff 2)
                (((A.map (Polynomial.eval s)).charpoly).coeff 1)
                (((A.map (Polynomial.eval s)).charpoly).coeff 0) := by
    intro s
    have hcoeff : ∀ k : ℕ, (cp.coeff k).eval s = ((A.map (Polynomial.eval s)).charpoly).coeff k := by
      intro k
      rw [← hcp_eval s, Polynomial.coeff_map]
      rfl
    simp only [p_disc, cubicDisc, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_ofNat, hcoeff]
  have hp_det_ne : p_det ≠ 0 := by
    intro h
    have := hp_det_eval 0
    rw [h, Polynomial.eval_zero] at this
    exact hdet0 this.symm
  have hp_disc_ne : p_disc ≠ 0 := by
    intro h
    have h0 := hp_disc_eval 0
    rw [h, Polynomial.eval_zero] at h0
    set d := (M₀.map (Polynomial.eval 0)).det
    have hA0 : A.map (Polynomial.eval 0) =
        d • ((M₀.map (Polynomial.eval 0))⁻¹ * (M₁.map (Polynomial.eval 0))) := by
      rw [hA_eval 0, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, smul_smul,
        mul_inv_cancel₀ hdet0, one_smul]
    rw [hA0, charpoly_smul_of_roots _ d r₀ r₁ r₂ hchar0, cubicDisc_of_roots] at h0
    have hne : (d * r₀ - d * r₁) ^ 2 * (d * r₁ - d * r₂) ^ 2 * (d * r₂ - d * r₀) ^ 2 ≠ 0 := by
      have h1 : d * r₀ - d * r₁ ≠ 0 := by
        rw [← mul_sub]; exact mul_ne_zero hdet0 (sub_ne_zero.mpr h01)
      have h2 : d * r₁ - d * r₂ ≠ 0 := by
        rw [← mul_sub]; exact mul_ne_zero hdet0 (sub_ne_zero.mpr h12)
      have h3 : d * r₂ - d * r₀ ≠ 0 := by
        rw [← mul_sub]; exact mul_ne_zero hdet0 (sub_ne_zero.mpr h02.symm)
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)) (pow_ne_zero 2 h3)
    exact hne h0.symm
  let P_all : ℂ[X] := X * p_det * p_disc
  have hP_ne : P_all ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hp_det_ne) hp_disc_ne
  have hinf : ∃ s : ℂ, P_all.eval s ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : Set.univ ⊆ (P_all.roots.toFinset : Set ℂ) := by
      intro s _; simp [Polynomial.mem_roots hP_ne, hall s]
    exact Set.infinite_univ ((Finset.finite_toSet _).subset hsub)
  rcases hinf with ⟨s, hs⟩
  simp only [P_all, Polynomial.eval_mul, Polynomial.eval_X] at hs
  have hs0 : s ≠ 0 := fun h => hs (by simp [h])
  have hs_det : (M₀.map (Polynomial.eval s)).det ≠ 0 := by
    rw [← hp_det_eval s]; intro h; exact hs (by simp [h])
  have hs_disc : cubicDisc (((A.map (Polynomial.eval s)).charpoly).coeff 2)
      (((A.map (Polynomial.eval s)).charpoly).coeff 1)
      (((A.map (Polynomial.eval s)).charpoly).coeff 0) ≠ 0 := by
    rw [← hp_disc_eval s]; intro h; exact hs (by simp [h])
  have hmon : (A.map (Polynomial.eval s)).charpoly.Monic := Matrix.charpoly_monic _
  have hdeg : (A.map (Polynomial.eval s)).charpoly.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim]; simp
  obtain ⟨ρ₀, ρ₁, ρ₂, hρ01, hρ02, hρ12, hρchar⟩ :=
    exists_distinct_roots_of_cubicDisc_ne_zero _ hmon hdeg hs_disc
  set ds := (M₀.map (Polynomial.eval s)).det
  have hscale : (M₀.map (Polynomial.eval s))⁻¹ * (M₁.map (Polynomial.eval s)) =
      ds⁻¹ • (A.map (Polynomial.eval s)) := by
    rw [hA_eval s, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul]
  have hchar_s := charpoly_smul_of_roots (A.map (Polynomial.eval s)) ds⁻¹ ρ₀ ρ₁ ρ₂ hρchar
  rw [← hscale] at hchar_s
  have hinv_ne : ds⁻¹ ≠ 0 := inv_ne_zero hs_det
  refine ⟨s, hs0, hasTripleRank_three_of_distinct_eigs _ _ hs_det
    (ds⁻¹ * ρ₀) (ds⁻¹ * ρ₁) (ds⁻¹ * ρ₂)
    (fun h => hρ01 (mul_left_cancel₀ hinv_ne h))
    (fun h => hρ02 (mul_left_cancel₀ hinv_ne h))
    (fun h => hρ12 (mul_left_cancel₀ hinv_ne h)) hchar_s⟩

/-- Embed a `2 × 2` matrix into the top-left corner of a `3 × 3` matrix. -/
def embed2 (C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => if hi : i.val < 2 then if hj : j.val < 2 then C ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

lemma embed2_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed2 (A * B) = embed2 A * embed2 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed2, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

lemma embed2_one : embed2 1 = diagRank 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embed2, diagRank]

/-- Any `2 × 2` matrix pair `(C, I₂)` embedded in `3 × 3` has triple rank at most `3`. -/
lemma hasTripleRank_embed2_le_three (C : Matrix (Fin 2) (Fin 2) ℂ) :
    HasTripleRank 3 ![embed2 C, diagRank 2, 0] := by
  -- Pick an eigenvalue `λ` of `C`.
  have hdeg : C.charpoly.natDegree = 2 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root C.charpoly (by
    intro h; rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic C).ne_zero, hdeg] at h
    norm_num at h)
  have hdet0 : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - C).det = 0 := by
    rw [det_smul_one_sub_eq_eval_charpoly]; exact hlam
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hv_eig : C.mulVec v = lam • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
    exact hv0.symm
  -- Complete `v ≠ 0` to an invertible `2 × 2` matrix `P`.
  have hP_ex : ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧ (fun i => P i 0) = v := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv_ne; ext i; fin_cases i <;> assumption
      refine ⟨!![v 0, 1; v 1, 0], ?_, ?_⟩
      · simp [Matrix.det_fin_two, h0, h1]
      · funext i; fin_cases i <;> simp
    · refine ⟨!![v 0, 0; v 1, 1], ?_, ?_⟩
      · simp [Matrix.det_fin_two, h0]
      · funext i; fin_cases i <;> simp
  obtain ⟨P, hP_det, hP_col0⟩ := hP_ex
  let U := P⁻¹ * C * P
  have hU10 : U 1 0 = 0 := by
    have hCP : (C * P) 0 0 = lam * P 0 0 ∧ (C * P) 1 0 = lam * P 1 0 := by
      have hcol : ∀ i, (C * P) i 0 = C.mulVec v i := by
        intro i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← hP_col0]
      constructor <;> rw [hcol, hv_eig, Pi.smul_apply, smul_eq_mul, ← hP_col0]
    have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det)
    have hcol0 : ∀ i, U i 0 = (P⁻¹ * (C * P)) i 0 := by
      intro i; simp [U, Matrix.mul_assoc]
    rw [hcol0 1, Matrix.mul_apply, Fin.sum_univ_two, hCP.1, hCP.2]
    have h10 := congrFun (congrFun hPinv 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
    calc P⁻¹ 1 0 * (lam * P 0 0) + P⁻¹ 1 1 * (lam * P 1 0)
        = lam * (P⁻¹ 1 0 * P 0 0 + P⁻¹ 1 1 * P 1 0) := by ring
      _ = lam * 0 := by rw [h10]
      _ = 0 := mul_zero _
  -- `U` is upper triangular (`U 1 0 = 0`), so `(embed2 U, diagRank 2, 0)` lies in `span(E₀₀, E₁₁, E₀₁)`.
  have hU_rank : HasTripleRank 3 ![embed2 U, diagRank 2, 0] := by
    let e0 : Fin 3 → ℂ := ![1, 0, 0]
    let e1 : Fin 3 → ℂ := ![0, 1, 0]
    refine ⟨![e0, e1, e0], ![e0, e1, e1],
            ![![U 0 0, 1, 0], ![U 1 1, 1, 0], ![U 0 1, 0, 0]], ?_⟩
    intro k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, embed2, diagRank, e0, e1, hU10]
  -- Conjugate back by `P3 = embed2 P + E₂₂`!
  let P3 : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
    if hi : i.val < 2 then if hj : j.val < 2 then P ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0
  let Q3 : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
    if hi : i.val < 2 then if hj : j.val < 2 then P⁻¹ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det)
  have hback : (fun k : Fin 3 => P3 * ![embed2 U, diagRank 2, 0] k * Q3) = ![embed2 C, diagRank 2, 0] := by
    have hmul : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, P3 * embed2 M * Q3 = embed2 (P * M * P⁻¹) := by
      intro M; ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, embed2];
         simp [P3, Q3])
    funext k
    fin_cases k
    · change P3 * embed2 U * Q3 = embed2 C
      rw [hmul]
      congr 1
      calc P * (P⁻¹ * C * P) * P⁻¹ = (P * P⁻¹) * C * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
        _ = C := by rw [hPinv, Matrix.one_mul, Matrix.mul_one]
    · change P3 * diagRank 2 * Q3 = diagRank 2
      rw [← embed2_one, hmul, Matrix.mul_one, hPinv]
    · simp
  rw [← hback]
  exact hasTripleRank_mul_left_right P3 Q3 hU_rank

/-- If a `2 × 2` matrix `C` has nonzero discriminant, `(embed2 C, diagRank 2, 0)` has rank at most `2`. -/
lemma hasTripleRank_embed2_le_two (C : Matrix (Fin 2) (Fin 2) ℂ)
    (hdisc : (C 0 0 - C 1 1) ^ 2 + 4 * C 0 1 * C 1 0 ≠ 0) :
    HasTripleRank 2 ![embed2 C, diagRank 2, 0] := by
  -- Find two distinct roots `r₀ ≠ r₁` of `C.charpoly`.
  have hdeg : C.charpoly.natDegree = 2 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hsplit : C.charpoly.Splits := IsAlgClosed.splits _
  have hcard : C.charpoly.roots.card = 2 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, hdeg]
  obtain ⟨l, hl⟩ := Quotient.exists_rep C.charpoly.roots
  change (l : Multiset ℂ) = C.charpoly.roots at hl
  have hlen : l.length = 2 := by
    have : (l : Multiset ℂ).card = 2 := by rwa [hl]
    simpa using this
  rcases List.length_eq_two.mp hlen with ⟨r₀, r₁, rfl⟩
  have hroots : C.charpoly.roots = {r₀, r₁} := by rw [← hl]; rfl
  have hprod : C.charpoly = (X - Polynomial.C r₀) * (X - Polynomial.C r₁) := by
    have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic C)
      (by rw [hcard, hdeg])
    rw [hroots] at this
    simpa using this.symm
  have hr01 : r₀ ≠ r₁ := by
    intro h; subst h
    -- Compare coefficients at `z = 0` and `z = 1` via `det_smul_one_sub_eq_eval_charpoly`:
    have hev : ∀ z : ℂ, (z - C 0 0) * (z - C 1 1) - C 0 1 * C 1 0 = (z - r₀) * (z - r₀) := by
      intro z
      have h1 := congrArg (Polynomial.eval z) hprod
      rw [← det_smul_one_sub_eq_eval_charpoly] at h1
      simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at h1
      simpa [mul_neg, neg_mul] using h1
    have h0 := hev 0
    have h1 := hev 1
    have htr : 2 * r₀ = C 0 0 + C 1 1 := by linear_combination h1 - h0
    have hdet : r₀ ^ 2 = C 0 0 * C 1 1 - C 0 1 * C 1 0 := by linear_combination -h0
    apply hdisc
    linear_combination -(C 0 0 + C 1 1 + 2 * r₀) * htr + 4 * hdet
  -- Pick eigenvectors `v₀, v₁` for `r₀, r₁`.
  have heig : ∀ r : ℂ, C.charpoly.eval r = 0 → ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ C.mulVec v = r • v := by
    intro r hr
    have hdet0 : (r • (1 : Matrix (Fin 2) (Fin 2) ℂ) - C).det = 0 := by
      rw [det_smul_one_sub_eq_eval_charpoly]; exact hr
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    refine ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
    exact hv0.symm
  obtain ⟨v₀, hv0_ne, hv0_eig⟩ := heig r₀ (by rw [hprod]; simp)
  obtain ⟨v₁, hv1_ne, hv1_eig⟩ := heig r₁ (by rw [hprod]; simp)
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![v₀ 0, v₁ 0; v₀ 1, v₁ 1]
  have hP_det : P.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hPc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : c 0 • v₀ + c 1 • v₁ = 0 := by
      ext i
      have hi := congrFun hPc i
      fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi ⊢ <;>
        linear_combination hi
    have hCsum : (c 0 * r₀) • v₀ + (c 1 * r₁) • v₁ = 0 := by
      have h1 := congrArg C.mulVec hsum
      rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hv0_eig, hv1_eig, smul_smul, smul_smul] at h1
      simpa [mul_comm] using h1
    have hc0 : (c 0 * (r₀ - r₁)) • v₀ = 0 := by
      have h1 : (c 0 * r₀) • v₀ + (c 1 * r₁) • v₁ - r₁ • (c 0 • v₀ + c 1 • v₁) = 0 := by
        rw [hCsum, hsum, smul_zero, sub_zero]
      rw [smul_add, smul_smul, smul_smul] at h1
      convert h1 using 1
      ext i; simp; ring
    rcases smul_eq_zero.mp hc0 with hsc | hv
    · have hc00 : c 0 = 0 := by
        rcases mul_eq_zero.mp hsc with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) hr01
      rw [hc00, zero_smul, zero_add] at hsum
      have hc10 : c 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hv1_ne
      exact hc_ne (funext fun i => by fin_cases i <;> assumption)
    · exact hv0_ne hv
  have hCP : C * P = P * diagonal ![r₀, r₁] := by
    ext i j
    fin_cases j
    · change (C * P) i 0 = (P * diagonal ![r₀, r₁]) i 0
      have h1 : (C * P) i 0 = C.mulVec v₀ i := by
        simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h1, hv0_eig, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
      fin_cases i <;> simp [P, mul_comm]
    · change (C * P) i 1 = (P * diagonal ![r₀, r₁]) i 1
      have h1 : (C * P) i 1 = C.mulVec v₁ i := by
        simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h1, hv1_eig, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
      fin_cases i <;> simp [P, mul_comm]
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det)
  let P3 : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
    if hi : i.val < 2 then if hj : j.val < 2 then P ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0
  let Q3 : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
    if hi : i.val < 2 then if hj : j.val < 2 then P⁻¹ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0
  have hdiag := hasTripleRank_diag_two ![r₀, r₁, 0] ![1, 1, 0] ![0, 0, 0] rfl rfl rfl
  have hback : (fun k : Fin 3 => P3 * ![diagonal ![r₀, r₁, 0], diagonal ![1, 1, 0], diagonal ![0, 0, 0]] k * Q3) =
      ![embed2 C, diagRank 2, 0] := by
    have hmul : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, P3 * embed2 M * Q3 = embed2 (P * M * P⁻¹) := by
      intro M; ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, embed2];
         simp [P3, Q3])
    have hd0 : diagonal ![r₀, r₁, 0] = embed2 (diagonal ![r₀, r₁]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [embed2]
    have hd1 : diagonal (![1, 1, 0] : Fin 3 → ℂ) = embed2 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [embed2]
    have hd2 : diagonal (![0, 0, 0] : Fin 3 → ℂ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    funext k
    fin_cases k
    · change P3 * diagonal ![r₀, r₁, 0] * Q3 = embed2 C
      rw [hd0, hmul]
      congr 1
      rw [← hCP, Matrix.mul_assoc, hPinv, Matrix.mul_one]
    · change P3 * diagonal (![1, 1, 0] : Fin 3 → ℂ) * Q3 = diagRank 2
      rw [hd1, hmul, Matrix.mul_one, hPinv, embed2_one]
    · simp [hd2]
  rw [← hback]
  exact hasTripleRank_mul_left_right P3 Q3 hdiag

/-- Every pair of `3 × 3` complex matrices has triple rank at most `4`. -/
lemma hasTripleRank_pair_le_four (B₀ B₁ : Matrix (Fin 3) (Fin 3) ℂ) :
    HasTripleRank 4 ![B₀, B₁, 0] := by
  -- Helper: handle the case where `B₁ = diagRank r` with `r ≤ 2`.
  have hle2 : ∀ (A₀ : Matrix (Fin 3) (Fin 3) ℂ) (r : ℕ), r ≤ 2 →
      HasTripleRank 4 ![A₀, diagRank r, 0] := by
    intro A₀ r hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · have h0 : diagRank 0 = 0 := by ext i j; simp [diagRank]
      rw [h0]
      exact hasTripleRank_mono (by omega) (hasTripleRank_single A₀)
    · have h1 : HasTripleRank 1 ![0, diagRank 1, 0] := by
        refine ⟨fun _ i => if i = 0 then 1 else 0, fun _ j => if j = 0 then 1 else 0,
                fun _ k => if k = 1 then 1 else 0, ?_⟩
        intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [diagRank]
      have hadd := hasTripleRank_add (hasTripleRank_single A₀) h1
      have heq : (fun k : Fin 3 => ![A₀, 0, 0] k + ![0, diagRank 1, 0] k) = ![A₀, diagRank 1, 0] := by
        funext k; fin_cases k <;> simp
      rwa [heq] at hadd
    · -- `r = 2`: `diagRank 2 = diag(1, 1, 0)`.
      by_cases h22 : A₀ 2 2 ≠ 0
      · -- Subtract 1 rank-1 matrix `(A₀ 2 2)⁻¹ • col2 * row2` to kill row 2 & col 2.
        let u : Fin 3 → ℂ := fun i => A₀ i 2
        let v : Fin 3 → ℂ := fun j => (A₀ 2 2)⁻¹ * A₀ 2 j
        let R1 : Matrix (Fin 3) (Fin 3) ℂ := fun i j => u i * v j
        let C : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
          A₀ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ - R1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        have hdecomp : ![A₀, diagRank 2, 0] = fun k => ![embed2 C, diagRank 2, 0] k + ![R1, 0, 0] k := by
          funext k; ext i j
          fin_cases k
          · change A₀ i j = embed2 C i j + R1 i j
            fin_cases i <;> fin_cases j <;>
              simp [embed2, C, R1, u, v, inv_mul_cancel₀ h22, mul_inv_cancel_left₀ h22]
          · simp
          · simp
        rw [hdecomp]
        have hR1 : HasTripleRank 1 ![R1, 0, 0] := by
          refine ⟨fun _ => u, fun _ => v, fun _ k => if k = 0 then 1 else 0, ?_⟩
          intro k i j; fin_cases k <;> simp [R1]
        exact hasTripleRank_add (hasTripleRank_embed2_le_three C) hR1
      · push Not at h22
        -- `A₀ 2 2 = 0`. Check if col 2 or row 2 is zero.
        by_cases hcol : A₀ 0 2 = 0 ∧ A₀ 1 2 = 0
        · let R1 : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (if i = 2 then 1 else 0) * A₀ 2 j
          let C : Matrix (Fin 2) (Fin 2) ℂ := fun i j => A₀ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          have hdecomp : ![A₀, diagRank 2, 0] = fun k => ![embed2 C, diagRank 2, 0] k + ![R1, 0, 0] k := by
            funext k; ext i j
            fin_cases k
            · change A₀ i j = embed2 C i j + R1 i j
              fin_cases i <;> fin_cases j <;> simp [embed2, C, R1, hcol.1, hcol.2, h22]
            · simp
            · simp
          rw [hdecomp]
          have hR1 : HasTripleRank 1 ![R1, 0, 0] := by
            refine ⟨fun _ i => if i = 2 then 1 else 0, fun _ j => A₀ 2 j,
                    fun _ k => if k = 0 then 1 else 0, ?_⟩
            intro k i j; fin_cases k <;> simp [R1]
          exact hasTripleRank_add (hasTripleRank_embed2_le_three C) hR1
        · by_cases hrow : A₀ 2 0 = 0 ∧ A₀ 2 1 = 0
          · let R1 : Matrix (Fin 3) (Fin 3) ℂ := fun i j => A₀ i 2 * (if j = 2 then 1 else 0)
            let C : Matrix (Fin 2) (Fin 2) ℂ := fun i j => A₀ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            have hdecomp : ![A₀, diagRank 2, 0] = fun k => ![embed2 C, diagRank 2, 0] k + ![R1, 0, 0] k := by
              funext k; ext i j
              fin_cases k
              · change A₀ i j = embed2 C i j + R1 i j
                fin_cases i <;> fin_cases j <;> simp [embed2, C, R1, hrow.1, hrow.2, h22]
              · simp
              · simp
            rw [hdecomp]
            have hR1 : HasTripleRank 1 ![R1, 0, 0] := by
              refine ⟨fun _ i => A₀ i 2, fun _ j => if j = 2 then 1 else 0,
                      fun _ k => if k = 0 then 1 else 0, ?_⟩
              intro k i j; fin_cases k <;> simp [R1]
            exact hasTripleRank_add (hasTripleRank_embed2_le_three C) hR1
          · -- Both col 2 (`c`) and row 2 (`r`) are nonzero in `ℂ²`.
            -- Consider `C(s) = C₀ - s • c rᵀ` for `s ∈ ℂ`, `s ≠ 0` (with `α = s⁻¹`).
            let C₀ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => A₀ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            let c : Fin 2 → ℂ := ![A₀ 0 2, A₀ 1 2]
            let rv : Fin 2 → ℂ := ![A₀ 2 0, A₀ 2 1]
            let C_s : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s i j => C₀ i j - s * c i * rv j
            by_cases hex : ∃ s : ℂ, s ≠ 0 ∧
                (C_s s 0 0 - C_s s 1 1) ^ 2 + 4 * C_s s 0 1 * C_s s 1 0 ≠ 0
            · rcases hex with ⟨s, hs0, hdisc⟩
              let R1 : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
                (![A₀ 0 2, A₀ 1 2, s⁻¹] i) * (![s * A₀ 2 0, s * A₀ 2 1, 1] j)
              let R2 : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
                (if i = 2 then -s⁻¹ else 0) * (if j = 2 then 1 else 0)
              have hdecomp : ![A₀, diagRank 2, 0] =
                  fun k => ![embed2 (C_s s), diagRank 2, 0] k + (![R1, 0, 0] k + ![R2, 0, 0] k) := by
                funext k; ext i j
                fin_cases k
                · change A₀ i j = embed2 (C_s s) i j + (R1 i j + R2 i j)
                  fin_cases i <;> fin_cases j <;>
                    simp [embed2, C_s, C₀, c, rv, R1, R2, h22, inv_mul_cancel_left₀ hs0] <;> ring
                · simp
                · simp
              rw [hdecomp]
              have hR1 : HasTripleRank 1 ![R1, 0, 0] := by
                refine ⟨fun _ => ![A₀ 0 2, A₀ 1 2, s⁻¹], fun _ => ![s * A₀ 2 0, s * A₀ 2 1, 1],
                        fun _ k => if k = 0 then 1 else 0, ?_⟩
                intro k i j; fin_cases k <;> simp [R1]
              have hR2 : HasTripleRank 1 ![R2, 0, 0] := by
                refine ⟨fun _ i => if i = 2 then -s⁻¹ else 0, fun _ j => if j = 2 then 1 else 0,
                        fun _ k => if k = 0 then 1 else 0, ?_⟩
                intro k i j; fin_cases k <;> simp [R2]
              have hsum := hasTripleRank_add (hasTripleRank_embed2_le_two (C_s s) hdisc)
                (hasTripleRank_add hR1 hR2)
              exact hsum
            · -- The quadratic `disc(C_s s)` vanishes for all `s ≠ 0`.
              push Not at hex
              have hzero : ∀ s : ℂ, s ≠ 0 →
                  (C_s s 0 0 - C_s s 1 1) ^ 2 + 4 * C_s s 0 1 * C_s s 1 0 = 0 := hex
              -- Evaluate at `s = 1, 2, 3` to extract the coefficients of the quadratic in `s`!
              have h1 := hzero 1 one_ne_zero
              have h2 := hzero 2 (by norm_num)
              have h3 := hzero 3 (by norm_num)
              set p2 : ℂ := (c 0 * rv 0 + c 1 * rv 1) ^ 2
              have hp2 : p2 = 0 := by
                have hid : (C_s 1 0 0 - C_s 1 1 1) ^ 2 + 4 * C_s 1 0 1 * C_s 1 1 0 -
                    2 * ((C_s 2 0 0 - C_s 2 1 1) ^ 2 + 4 * C_s 2 0 1 * C_s 2 1 0) +
                    ((C_s 3 0 0 - C_s 3 1 1) ^ 2 + 4 * C_s 3 0 1 * C_s 3 1 0) = 2 * p2 := by
                  simp only [C_s, p2]; ring
                rw [h1, h2, h3] at hid
                linear_combination -hid / 2
              have hdot : c 0 * rv 0 + c 1 * rv 1 = 0 := sq_eq_zero_iff.mp hp2
              -- Also at `s = 0` (by `3*h1 - 3*h2 + h3`):
              have hdisc0 : (C₀ 0 0 - C₀ 1 1) ^ 2 + 4 * C₀ 0 1 * C₀ 1 0 = 0 := by
                have hid : 3 * ((C_s 1 0 0 - C_s 1 1 1) ^ 2 + 4 * C_s 1 0 1 * C_s 1 1 0) -
                    3 * ((C_s 2 0 0 - C_s 2 1 1) ^ 2 + 4 * C_s 2 0 1 * C_s 2 1 0) +
                    ((C_s 3 0 0 - C_s 3 1 1) ^ 2 + 4 * C_s 3 0 1 * C_s 3 1 0) =
                    (C₀ 0 0 - C₀ 1 1) ^ 2 + 4 * C₀ 0 1 * C₀ 1 0 := by
                  simp only [C_s]; ring
                rw [h1, h2, h3] at hid
                linear_combination -hid
              -- And the linear coefficient in `s` is `0`:
              have hlin : -2 * (C₀ 0 0 - C₀ 1 1) * (c 0 * rv 0 - c 1 * rv 1) -
                  4 * (C₀ 0 1 * c 1 * rv 0 + C₀ 1 0 * c 0 * rv 1) = 0 := by
                have hid : ((C_s 1 0 0 - C_s 1 1 1) ^ 2 + 4 * C_s 1 0 1 * C_s 1 1 0) -
                    ((C₀ 0 0 - C₀ 1 1) ^ 2 + 4 * C₀ 0 1 * C₀ 1 0) - p2 =
                    -2 * (C₀ 0 0 - C₀ 1 1) * (c 0 * rv 0 - c 1 * rv 1) -
                    4 * (C₀ 0 1 * c 1 * rv 0 + C₀ 1 0 * c 0 * rv 1) := by
                  simp only [C_s, p2]; ring
                rw [h1, hdisc0, hp2] at hid
                linear_combination -hid
              -- Set `lam = (C₀ 0 0 + C₀ 1 1) / 2`. We claim `A₀ - lam • diagRank 2` has rank ≤ 2!
              -- Specifically, `C₀ - lam • I₂` is a `2 × 2` nilpotent matrix with `(C₀ - lam • I₂) * c`
              -- and `rvᵀ * (C₀ - lam • I₂)` both proportional to `c` and `rvᵀ`!
              -- Even simpler: check directly that `C₀ - lam • I₂ = k • c * rvᵀ` for some `k`!
              set lam : ℂ := (C₀ 0 0 + C₀ 1 1) / 2
              -- Since `c ≠ 0`, `rv ≠ 0`, and `c 0 * rv 0 + c 1 * rv 1 = 0`, we have `c * rvᵀ` is a
              -- nonzero `2 × 2` nilpotent matrix, and `C₀ - lam • I₂` has trace 0, det 0, and
              -- `tr((C₀ - lam • I₂) * (c * rvᵀ)) = 0` — wait: over `ℂ`, let's verify!
              -- In fact, `A₀ - lam • diagRank 2` has ALL `3 × 3` minors 0, wait: even simpler,
              -- `A₀ - lam • diagRank 2` has rank ≤ 2 because `C₀ - lam • I₂` is a scalar multiple of `c * rvᵀ`
              -- OR we just write `A₀ - lam • diagRank 2 = u₁ v₁ᵀ + u₂ v₂ᵀ` explicitly!
              have hrank2 : ∃ (u₁ v₁ u₂ v₂ : Fin 3 → ℂ),
                  ∀ i j, (A₀ - lam • diagRank 2) i j = u₁ i * v₁ j + u₂ i * v₂ j := by
                -- Since `c ≠ 0` and `rv ≠ 0` with `c 0 * rv 0 + c 1 * rv 1 = 0`,
                -- there exists `μ ≠ 0` with `rv 0 = -μ * c 1` and `rv 1 = μ * c 0`!
                have hcr_rel : ∃ μ : ℂ, μ ≠ 0 ∧ rv 0 = -μ * c 1 ∧ rv 1 = μ * c 0 := by
                  by_cases hc0 : c 0 = 0
                  · have hc1 : c 1 ≠ 0 := fun h => hcol ⟨hc0, h⟩
                    have hrv1 : rv 1 = 0 := by
                      rw [hc0, zero_mul, zero_add] at hdot
                      exact (mul_eq_zero.mp hdot).resolve_left hc1
                    have hrv0 : rv 0 ≠ 0 := fun h => hrow ⟨h, hrv1⟩
                    refine ⟨-rv 0 / c 1, div_ne_zero (neg_ne_zero.mpr hrv0) hc1, ?_, ?_⟩
                    · field_simp [hc1]
                    · simp [hc0, hrv1]
                  · refine ⟨rv 1 / c 0, ?_, ?_, ?_⟩
                    · intro h0
                      have hrv1 : rv 1 = 0 := by
                        have := div_eq_zero_iff.mp h0
                        exact this.resolve_right hc0
                      have hrv0 : rv 0 = 0 := by
                        rw [hrv1, mul_zero, add_zero] at hdot
                        exact (mul_eq_zero.mp hdot).resolve_left hc0
                      exact hrow ⟨hrv0, hrv1⟩
                    · field_simp [hc0]; linear_combination hdot
                    · field_simp [hc0]
                rcases hcr_rel with ⟨μ, hμ, hrv0, hrv1⟩
                -- Substitute `rv 0 = -μ c 1, rv 1 = μ c 0` into `hlin`!
                -- `hlin` becomes `2 μ * ((C₀ 0 0 - C₀ 1 1) c 0 c 1 + C₀ 0 1 c 1² - C₀ 1 0 c 0²) = 0`!
                have hquad : (C₀ 0 0 - C₀ 1 1) * c 0 * c 1 + C₀ 0 1 * c 1 ^ 2 - C₀ 1 0 * c 0 ^ 2 = 0 := by
                  have h1 : 4 * μ * ((C₀ 0 0 - C₀ 1 1) * c 0 * c 1 +
                      C₀ 0 1 * c 1 ^ 2 - C₀ 1 0 * c 0 ^ 2) = 0 := by
                    rw [hrv0, hrv1] at hlin
                    linear_combination hlin
                  exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hμ)
                -- Now `(C₀ - lam • I₂) * c = α • c`? No, check `(C₀ - lam • I₂) * c = 0`!
                -- Let `B = C₀ - lam • I₂`. Then `B 0 0 = (C₀ 0 0 - C₀ 1 1)/2 = - B 1 1`,
                -- `B 0 0² + B 0 1 * B 1 0 = 0` (from `hdisc0`), and
                -- `2 B 0 0 * c 0 * c 1 + B 0 1 * c 1² - B 1 0 * c 0² = 0` (from `hquad`).
                -- Notice `(B 0 0 * c 0 + B 0 1 * c 1)² = B 0 0² c 0² + 2 B 0 0 B 0 1 c 0 c 1 + B 0 1² c 1²`
                -- `= B 0 1 * (-B 1 0 c 0² + 2 B 0 0 c 0 c 1 + B 0 1 c 1²) = 0`!!
                -- SO `B * c = 0`!!
                have hBc0 : (C₀ 0 0 - lam) * c 0 + C₀ 0 1 * c 1 = 0 := by
                  apply sq_eq_zero_iff.mp
                  linear_combination (c 0 ^ 2 / 4) * hdisc0 + C₀ 0 1 * hquad
                have hBc1 : C₀ 1 0 * c 0 + (C₀ 1 1 - lam) * c 1 = 0 := by
                  apply sq_eq_zero_iff.mp
                  linear_combination (c 1 ^ 2 / 4) * hdisc0 - C₀ 1 0 * hquad
                by_cases hc0 : c 0 = 0
                · have hc1 : c 1 ≠ 0 := fun h => hcol ⟨hc0, h⟩
                  have hrv1' : rv 1 = 0 := by simp [hrv1, hc0]
                  have hrv0' : rv 0 ≠ 0 := fun h => hrow ⟨h, hrv1'⟩
                  have hB01 : C₀ 0 1 = 0 := by
                    rw [hc0, mul_zero, zero_add] at hBc0
                    exact (mul_eq_zero.mp hBc0).resolve_right hc1
                  have hB11 : C₀ 1 1 - lam = 0 := by
                    rw [hc0, mul_zero, zero_add] at hBc1
                    exact (mul_eq_zero.mp hBc1).resolve_right hc1
                  have hB00 : C₀ 0 0 - lam = 0 := by linear_combination -hB11
                  have hA00 : A₀ 0 0 - lam = 0 := hB00
                  have hA01 : A₀ 0 1 = 0 := hB01
                  have hA02 : A₀ 0 2 = 0 := hc0
                  have hA11 : A₀ 1 1 - lam = 0 := hB11
                  have hA21 : A₀ 2 1 = 0 := hrv1'
                  have hA20 : A₀ 2 0 ≠ 0 := hrv0'
                  refine ⟨![0, A₀ 1 0 / A₀ 2 0, 1], ![A₀ 2 0, 0, 0], ![0, A₀ 1 2, 0], ![0, 0, 1], ?_⟩
                  intro i j
                  fin_cases i <;> fin_cases j <;>
                    simp [diagRank, h22, hA00, hA01, hA02, hA11, hA21, div_mul_cancel₀ _ hA20]
                · have hrv1' : rv 1 ≠ 0 := by rw [hrv1]; exact mul_ne_zero hμ hc0
                  let w0 : ℂ := C₀ 0 1 / rv 1
                  let w1 : ℂ := (C₀ 1 1 - lam) / rv 1
                  have hw0 : w0 * rv 0 = C₀ 0 0 - lam := by
                    have h1 : C₀ 0 1 * rv 0 = (C₀ 0 0 - lam) * rv 1 := by
                      rw [hrv0, hrv1]; linear_combination -μ * hBc0
                    simp only [w0]; rw [div_mul_eq_mul_div, h1, mul_div_cancel_right₀ _ hrv1']
                  have hw1 : w1 * rv 0 = C₀ 1 0 := by
                    have h1 : (C₀ 1 1 - lam) * rv 0 = C₀ 1 0 * rv 1 := by
                      rw [hrv0, hrv1]; linear_combination -μ * hBc1
                    simp only [w1]; rw [div_mul_eq_mul_div, h1, mul_div_cancel_right₀ _ hrv1']
                  have hA21 : A₀ 2 1 ≠ 0 := hrv1'
                  have hw0' : w0 * A₀ 2 0 = A₀ 0 0 - lam := hw0
                  have hw1' : w1 * A₀ 2 0 = A₀ 1 0 := hw1
                  have hw0_1 : w0 * A₀ 2 1 = A₀ 0 1 := div_mul_cancel₀ _ hA21
                  have hw1_1 : w1 * A₀ 2 1 = A₀ 1 1 - lam := div_mul_cancel₀ _ hA21
                  refine ⟨![w0, w1, 1], ![A₀ 2 0, A₀ 2 1, 0], ![A₀ 0 2, A₀ 1 2, 0], ![0, 0, 1], ?_⟩
                  intro i j
                  fin_cases i <;> fin_cases j <;>
                    simp [diagRank, h22, hw0', hw1', hw0_1, hw1_1]
              -- Now `A₀ - lam • diagRank 2` has rank ≤ 2 and `diagRank 2` has rank ≤ 2, so total ≤ 4!
              rcases hrank2 with ⟨u₁, v₁, u₂, v₂, hA₀_sub⟩
              have hsub_rank : HasTripleRank 2 ![A₀ - lam • diagRank 2, 0, 0] := by
                refine ⟨![u₁, u₂], ![v₁, v₂], fun _ k => if k = 0 then 1 else 0, ?_⟩
                intro k i j; fin_cases k <;> simp [Fin.sum_univ_two, hA₀_sub]
              have hd2_rank : HasTripleRank 2 ![lam • diagRank 2, diagRank 2, 0] := by
                have hd := hasTripleRank_diag_two ![lam, lam, 0] ![1, 1, 0] ![0, 0, 0] rfl rfl rfl
                have heq : ![diagonal ![lam, lam, 0], diagonal ![1, 1, 0], diagonal ![0, 0, 0]] =
                    ![lam • diagRank 2, diagRank 2, 0] := by
                  funext k; ext i j
                  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [diagRank]
                rwa [heq] at hd
              have hadd := hasTripleRank_add hsub_rank hd2_rank
              have heq : (fun k : Fin 3 => ![A₀ - lam • diagRank 2, 0, 0] k +
                  ![lam • diagRank 2, diagRank 2, 0] k) = ![A₀, diagRank 2, 0] := by
                funext k; fin_cases k <;> simp
              rwa [heq] at hadd
  -- Now reduce arbitrary `(B₀, B₁)` to `r ≤ 2`.
  obtain ⟨P, Q, r, hP_det, hQ_det, hr3, hPMQ⟩ := exists_diag_rank_form B₁
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det)
  have hQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det)
  have hback : ∀ A₀ A₁ : Matrix (Fin 3) (Fin 3) ℂ,
      HasTripleRank 4 ![P * A₀ * Q, P * A₁ * Q, 0] → HasTripleRank 4 ![A₀, A₁, 0] := by
    intro A₀ A₁ h
    have hm := hasTripleRank_mul_left_right P⁻¹ Q⁻¹ h
    have heq : (fun k : Fin 3 => P⁻¹ * ![P * A₀ * Q, P * A₁ * Q, 0] k * Q⁻¹) = ![A₀, A₁, 0] := by
      funext k
      fin_cases k
      · calc P⁻¹ * (P * A₀ * Q) * Q⁻¹ = (P⁻¹ * P) * A₀ * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
          _ = A₀ := by rw [hPinv, hQinv, Matrix.one_mul, Matrix.mul_one]
      · calc P⁻¹ * (P * A₁ * Q) * Q⁻¹ = (P⁻¹ * P) * A₁ * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
          _ = A₁ := by rw [hPinv, hQinv, Matrix.one_mul, Matrix.mul_one]
      · simp
    rwa [heq] at hm
  apply hback B₀ B₁
  rw [hPMQ]
  by_cases hr2 : r ≤ 2
  · exact hle2 (P * B₀ * Q) r hr2
  · have hr_eq : r = 3 := by omega
    subst hr_eq
    have hd3 : diagRank 3 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagRank]
    rw [hd3]
    -- `B₁' = 1`: pick an eigenvalue `lam` of `A₀ = P * B₀ * Q`, shift `A₀' = A₀ - lam • 1` (singular!).
    set A₀ := P * B₀ * Q
    have hdeg : A₀.charpoly.natDegree = 3 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root A₀.charpoly (by
      intro h; rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A₀).ne_zero, hdeg] at h
      norm_num at h)
    have hdet0 : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A₀).det = 0 := by
      rw [det_smul_one_sub_eq_eval_charpoly]; exact hlam
    set A₀' := A₀ - lam • 1
    have hdetA₀' : A₀'.det = 0 := by
      have hneg : A₀' = -(lam • 1 - A₀) := by simp [A₀']
      rw [hneg, Matrix.det_neg, Fintype.card_fin, hdet0, mul_zero]
    -- Put `A₀'` in `diagRank r'` form; since `det A₀' = 0`, `r' ≤ 2`!
    obtain ⟨P', Q', r', hP'_det, hQ'_det, hr'3, hP'Q'⟩ := exists_diag_rank_form A₀'
    have hr'2 : r' ≤ 2 := by
      by_contra hgt
      have hr'3' : r' = 3 := by omega
      subst hr'3'
      have hd3' : diagRank 3 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagRank]
      have hdet1 := congrArg Matrix.det hP'Q'
      rw [Matrix.det_mul, Matrix.det_mul, hdetA₀', hd3', Matrix.det_one] at hdet1
      simp at hdet1
    have h4' : HasTripleRank 4 ![P' * 1 * Q', diagRank r', 0] := hle2 (P' * 1 * Q') r' hr'2
    rw [← hP'Q'] at h4'
    have hP'inv : P'⁻¹ * P' = 1 := Matrix.nonsing_inv_mul P' (isUnit_iff_ne_zero.mpr hP'_det)
    have hQ'inv : Q' * Q'⁻¹ = 1 := Matrix.mul_nonsing_inv Q' (isUnit_iff_ne_zero.mpr hQ'_det)
    have h4_swap : HasTripleRank 4 ![1, A₀', 0] := by
      have hm := hasTripleRank_mul_left_right P'⁻¹ Q'⁻¹ h4'
      have heq : (fun k : Fin 3 => P'⁻¹ * ![P' * 1 * Q', P' * A₀' * Q', 0] k * Q'⁻¹) = ![1, A₀', 0] := by
        funext k
        fin_cases k
        · calc P'⁻¹ * (P' * 1 * Q') * Q'⁻¹ = (P'⁻¹ * P') * 1 * (Q' * Q'⁻¹) := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hP'inv, hQ'inv, Matrix.one_mul, Matrix.mul_one]
        · calc P'⁻¹ * (P' * A₀' * Q') * Q'⁻¹ = (P'⁻¹ * P') * A₀' * (Q' * Q'⁻¹) := by simp only [Matrix.mul_assoc]
            _ = A₀' := by rw [hP'inv, hQ'inv, Matrix.one_mul, Matrix.mul_one]
        · simp
      rwa [heq] at hm
    -- Mix slices: `A₀ = lam • 1 + A₀'`, `1 = 1`.
    let M_mix : Matrix (Fin 3) (Fin 3) ℂ := !![lam, 1, 0; 1, 0, 0; 0, 0, 0]
    have hmix := hasTripleRank_slice_mix M_mix h4_swap
    have heq : (fun k : Fin 3 => ∑ m : Fin 3, M_mix k m • ![1, A₀', 0] m) = ![A₀, 1, 0] := by
      funext k
      fin_cases k <;> simp [M_mix, Fin.sum_univ_three, A₀']
    rwa [heq] at hmix

/-- Helper: every triple `![B₀, B₁, diagRank r]` with `r ≤ 2` has triple rank at most `5`. -/
lemma hasTripleRank_triple_le_five_of_diagRank (B₀ B₁ : Matrix (Fin 3) (Fin 3) ℂ) (r : ℕ) (hr : r ≤ 2) :
    HasTripleRank 5 ![B₀, B₁, diagRank r] := by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · have h0 : diagRank 0 = 0 := by ext i j; simp [diagRank]
      rw [h0]
      exact hasTripleRank_mono (by omega) (hasTripleRank_pair_le_four B₀ B₁)
    · have h1 : HasTripleRank 1 ![0, 0, diagRank 1] := by
        refine ⟨fun _ i => if i = 0 then 1 else 0, fun _ j => if j = 0 then 1 else 0,
                fun _ k => if k = 2 then 1 else 0, ?_⟩
        intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [diagRank]
      have hadd := hasTripleRank_add (hasTripleRank_pair_le_four B₀ B₁) h1
      have heq : (fun k : Fin 3 => ![B₀, B₁, 0] k + ![0, 0, diagRank 1] k) = ![B₀, B₁, diagRank 1] := by
        funext k; fin_cases k <;> simp
      rwa [heq] at hadd
    · -- `r = 2`: `diagRank 2 = diag(1, 1, 0)`.
      -- Subcase A: `B₀ 2 2 ≠ 0`.
      have hsubA : ∀ (C₀ C₁ : Matrix (Fin 3) (Fin 3) ℂ), C₀ 2 2 ≠ 0 →
          HasTripleRank 5 ![C₀, C₁, diagRank 2] := by
        intro C₀ C₁ h22
        -- Pick `λ₀, λ₁` distinct and both `≠ C₁ 2 2 / C₀ 2 2`.
        set r₂ : ℂ := C₁ 2 2 / C₀ 2 2
        set r₀ : ℂ := r₂ + 1
        set r₁ : ℂ := r₂ + 2
        have h01 : r₀ ≠ r₁ := by intro h; apply (by norm_num : (1 : ℂ) ≠ 2); linear_combination h
        have h02 : r₀ ≠ r₂ := by intro h; apply (by norm_num : (1 : ℂ) ≠ 0); linear_combination h
        have h12 : r₁ ≠ r₂ := by intro h; apply (by norm_num : (2 : ℂ) ≠ 0); linear_combination h
        -- `M₀(s) = diag(s, s, 1) * C₀ + diag(1, 1, 0)`, `M₁(s) = diag(s, s, 1) * C₁ + diag(r₀, r₁, 0)`.
        let R_s : Matrix (Fin 3) (Fin 3) ℂ[X] := diagonal ![X, X, 1]
        let M₀ : Matrix (Fin 3) (Fin 3) ℂ[X] := R_s * C₀.map C + diagonal ![1, 1, 0]
        let M₁ : Matrix (Fin 3) (Fin 3) ℂ[X] := R_s * C₁.map C + diagonal ![C r₀, C r₁, 0]
        have hM₀0 : M₀.map (Polynomial.eval 0) =
            !![1, 0, 0; 0, 1, 0; C₀ 2 0, C₀ 2 1, C₀ 2 2] := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [M₀, R_s, Matrix.mul_apply, Fin.sum_univ_three]
        have hM₁0 : M₁.map (Polynomial.eval 0) =
            !![r₀, 0, 0; 0, r₁, 0; C₁ 2 0, C₁ 2 1, C₁ 2 2] := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [M₁, R_s, Matrix.mul_apply, Fin.sum_univ_three]
        have hdet0 : (M₀.map (Polynomial.eval 0)).det ≠ 0 := by
          rw [hM₀0]; simp [Matrix.det_fin_three, h22]
        have hchar0 : ((M₀.map (Polynomial.eval 0))⁻¹ * (M₁.map (Polynomial.eval 0))).charpoly =
            (X - C r₀) * (X - C r₁) * (X - C r₂) := by
          apply Polynomial.funext
          intro z
          rw [← det_smul_one_sub_eq_eval_charpoly]
          have h1 : z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
              (M₀.map (Polynomial.eval 0))⁻¹ * (M₁.map (Polynomial.eval 0)) =
              (M₀.map (Polynomial.eval 0))⁻¹ *
                (z • (M₀.map (Polynomial.eval 0)) - (M₁.map (Polynomial.eval 0))) := by
            rw [Matrix.mul_sub, Matrix.mul_smul,
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0)]
          rw [h1, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hM₀0, hM₁0]
          simp [Matrix.det_fin_three, r₂]
          field_simp [h22]
        obtain ⟨s, hs0, hrank3⟩ := exists_perturbation_rank_three M₀ M₁ r₀ r₁ r₂ h01 h02 h12 hdet0 hchar0
        -- Undo `diag(s, s, 1)` on the left to get `HasTripleRank 3 ![C₀ + diag(s⁻¹, s⁻¹, 0), C₁ + diag(s⁻¹ r₀, s⁻¹ r₁, 0), 0]`.
        let Rinv : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![s⁻¹, s⁻¹, 1]
        have h3 := hasTripleRank_mul_left_right Rinv 1 hrank3
        have h3_eq : (fun k : Fin 3 => Rinv * ![M₀.map (Polynomial.eval s), M₁.map (Polynomial.eval s), 0] k * 1) =
            ![C₀ + diagonal ![s⁻¹, s⁻¹, 0], C₁ + diagonal ![s⁻¹ * r₀, s⁻¹ * r₁, 0], 0] := by
          funext k
          rw [Matrix.mul_one]
          ext i j
          fin_cases k
          · change (Rinv * M₀.map (Polynomial.eval s)) i j = (C₀ + diagonal ![s⁻¹, s⁻¹, 0]) i j
            fin_cases i <;> fin_cases j <;>
              simp [Rinv, M₀, R_s, Matrix.mul_apply, Fin.sum_univ_three] <;>
              field_simp [hs0]
          · change (Rinv * M₁.map (Polynomial.eval s)) i j = (C₁ + diagonal ![s⁻¹ * r₀, s⁻¹ * r₁, 0]) i j
            fin_cases i <;> fin_cases j <;>
              simp [Rinv, M₁, R_s, Matrix.mul_apply, Fin.sum_univ_three] <;>
              field_simp [hs0]
          · simp
        rw [h3_eq] at h3
        -- Add the rank-2 diagonal correction `![diagonal ![-s⁻¹, -s⁻¹, 0], diagonal ![-(s⁻¹*r₀), -(s⁻¹*r₁), 0], diagRank 2]`.
        have h2 := hasTripleRank_diag_two ![-s⁻¹, -s⁻¹, 0] ![-(s⁻¹ * r₀), -(s⁻¹ * r₁), 0] ![1, 1, 0]
          rfl rfl rfl
        have hadd := hasTripleRank_add h3 h2
        have heq : (fun k : Fin 3 =>
            ![C₀ + diagonal ![s⁻¹, s⁻¹, 0], C₁ + diagonal ![s⁻¹ * r₀, s⁻¹ * r₁, 0], 0] k +
            ![diagonal ![-s⁻¹, -s⁻¹, 0], diagonal ![-(s⁻¹ * r₀), -(s⁻¹ * r₁), 0], diagonal ![1, 1, 0]] k) =
            ![C₀, C₁, diagRank 2] := by
          funext k; ext i j
          fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [diagRank]
        rwa [heq] at hadd
      by_cases h0_22 : B₀ 2 2 ≠ 0
      · exact hsubA B₀ B₁ h0_22
      · by_cases h1_22 : B₁ 2 2 ≠ 0
        · -- Swap slices 0 and 1!
          have hswap := hsubA B₁ B₀ h1_22
          let M_sw : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
          have hmix := hasTripleRank_slice_mix M_sw hswap
          have heq : (fun k : Fin 3 => ∑ m : Fin 3, M_sw k m • ![B₁, B₀, diagRank 2] m) =
              ![B₀, B₁, diagRank 2] := by
            funext k; fin_cases k <;> simp [M_sw, Fin.sum_univ_three]
          rwa [heq] at hmix
        · -- Both `B₀ 2 2 = 0` and `B₁ 2 2 = 0`!
          push Not at h0_22 h1_22
          -- Check if rows `(B₀ 2 0, B₀ 2 1)` and `(B₁ 2 0, B₁ 2 1)` are linearly dependent.
          by_cases hrow_dep : B₀ 2 0 * B₁ 2 1 - B₀ 2 1 * B₁ 2 0 = 0
          · -- Row 2 of all three slices lies in a 1D span `ℂ • rv`, so 1 rank-1 term kills row 2!
            have hex_r : ∃ (rv : Fin 3 → ℂ) (a b : ℂ),
                (∀ j, B₀ 2 j = a * rv j) ∧ (∀ j, B₁ 2 j = b * rv j) := by
              by_cases h0z : B₀ 2 0 = 0 ∧ B₀ 2 1 = 0
              · refine ⟨fun j => B₁ 2 j, 0, 1, ?_, ?_⟩
                · intro j; fin_cases j <;> simp [h0z.1, h0z.2, h0_22]
                · intro j; simp
              · by_cases h00 : B₀ 2 0 ≠ 0
                · refine ⟨fun j => B₀ 2 j, 1, B₁ 2 0 / B₀ 2 0, fun _ => by simp, ?_⟩
                  intro j; fin_cases j
                  · simp [div_mul_cancel₀ _ h00]
                  · change B₁ 2 1 = B₁ 2 0 / B₀ 2 0 * B₀ 2 1
                    field_simp [h00]; linear_combination hrow_dep
                  · simp [h0_22, h1_22]
                · push Not at h00
                  have h01 : B₀ 2 1 ≠ 0 := fun h => h0z ⟨h00, h⟩
                  have h10 : B₁ 2 0 = 0 := by
                    rw [h00, zero_mul, zero_sub, neg_eq_zero] at hrow_dep
                    exact (mul_eq_zero.mp hrow_dep).resolve_left h01
                  refine ⟨fun j => B₀ 2 j, 1, B₁ 2 1 / B₀ 2 1, fun _ => by simp, ?_⟩
                  intro j; fin_cases j
                  · simp [h00, h10]
                  · simp [div_mul_cancel₀ _ h01]
                  · simp [h0_22, h1_22]
            rcases hex_r with ⟨rv, a, b, hB0_r, hB1_r⟩
            let R1 : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k i j =>
              (![a, b, 0] k) * (if i = 2 then 1 else 0) * rv j
            have hR1 : HasTripleRank 1 R1 := hasTripleRank_one (fun i => if i = 2 then 1 else 0) rv ![a, b, 0]
            let Z : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k => ![B₀, B₁, diagRank 2] k - R1 k
            -- Row 2 of `Z k` is identically 0 for all `k`! Swap slice and row to get a pair `![C₀, C₁, 0]`!
            have hZ_row2 : ∀ k j, Z k 2 j = 0 := by
              intro k j
              fin_cases k
              · change B₀ 2 j - a * 1 * rv j = 0; rw [hB0_r j]; ring
              · change B₁ 2 j - b * 1 * rv j = 0; rw [hB1_r j]; ring
              · change diagRank 2 2 j - 0 * 1 * rv j = 0; simp [diagRank]
            have hZ_rank : HasTripleRank 4 Z := by
              let C₀ : Matrix (Fin 3) (Fin 3) ℂ := fun k j => Z k 0 j
              let C₁ : Matrix (Fin 3) (Fin 3) ℂ := fun k j => Z k 1 j
              have h4 := hasTripleRank_swap_slice_row (hasTripleRank_pair_le_four C₀ C₁)
              have heq : (fun k i j => ![C₀, C₁, 0] i k j) = Z := by
                funext k i j; fin_cases i
                · rfl
                · rfl
                · simp [hZ_row2 k j]
              rwa [heq] at h4
            have hadd := hasTripleRank_add hZ_rank hR1
            have heq : (fun k => Z k + R1 k) = ![B₀, B₁, diagRank 2] := by
              funext k; simp [Z]
            rwa [heq] at hadd
          · -- Check if cols `(B₀ 0 2, B₀ 1 2)` and `(B₁ 0 2, B₁ 1 2)` are linearly dependent.
            by_cases hcol_dep : B₀ 0 2 * B₁ 1 2 - B₀ 1 2 * B₁ 0 2 = 0
            · have hex_c : ∃ (cv : Fin 3 → ℂ) (a b : ℂ),
                  (∀ i, B₀ i 2 = a * cv i) ∧ (∀ i, B₁ i 2 = b * cv i) := by
                by_cases h0z : B₀ 0 2 = 0 ∧ B₀ 1 2 = 0
                · refine ⟨fun i => B₁ i 2, 0, 1, ?_, ?_⟩
                  · intro i; fin_cases i <;> simp [h0z.1, h0z.2, h0_22]
                  · intro i; simp
                · by_cases h00 : B₀ 0 2 ≠ 0
                  · refine ⟨fun i => B₀ i 2, 1, B₁ 0 2 / B₀ 0 2, fun _ => by simp, ?_⟩
                    intro i; fin_cases i
                    · simp [div_mul_cancel₀ _ h00]
                    · change B₁ 1 2 = B₁ 0 2 / B₀ 0 2 * B₀ 1 2
                      field_simp [h00]; linear_combination hcol_dep
                    · simp [h0_22, h1_22]
                  · push Not at h00
                    have h10 : B₀ 1 2 ≠ 0 := fun h => h0z ⟨h00, h⟩
                    have h1_0 : B₁ 0 2 = 0 := by
                      rw [h00, zero_mul, zero_sub, neg_eq_zero] at hcol_dep
                      exact (mul_eq_zero.mp hcol_dep).resolve_left h10
                    refine ⟨fun i => B₀ i 2, 1, B₁ 1 2 / B₀ 1 2, fun _ => by simp, ?_⟩
                    intro i; fin_cases i
                    · simp [h00, h1_0]
                    · simp [div_mul_cancel₀ _ h10]
                    · simp [h0_22, h1_22]
              rcases hex_c with ⟨cv, a, b, hB0_c, hB1_c⟩
              let R1 : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k i j =>
                (![a, b, 0] k) * cv i * (if j = 2 then 1 else 0)
              have hR1 : HasTripleRank 1 R1 := hasTripleRank_one cv (fun j => if j = 2 then 1 else 0) ![a, b, 0]
              let Z : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k => ![B₀, B₁, diagRank 2] k - R1 k
              have hZ_col2 : ∀ k i, Z k i 2 = 0 := by
                intro k i
                fin_cases k
                · change B₀ i 2 - a * cv i * 1 = 0; rw [hB0_c i]; ring
                · change B₁ i 2 - b * cv i * 1 = 0; rw [hB1_c i]; ring
                · change diagRank 2 i 2 - 0 * cv i * 1 = 0
                  fin_cases i <;> simp [diagRank]
              have hZ_rank : HasTripleRank 4 Z := by
                let C₀ : Matrix (Fin 3) (Fin 3) ℂ := fun i k => Z k i 0
                let C₁ : Matrix (Fin 3) (Fin 3) ℂ := fun i k => Z k i 1
                have h4 := hasTripleRank_swap_slice_col (hasTripleRank_pair_le_four C₀ C₁)
                have heq : (fun k i j => ![C₀, C₁, 0] j i k) = Z := by
                  funext k i j; fin_cases j
                  · rfl
                  · rfl
                  · simp [hZ_col2 k i]
                rwa [heq] at h4
              have hadd := hasTripleRank_add hZ_rank hR1
              have heq : (fun k => Z k + R1 k) = ![B₀, B₁, diagRank 2] := by
                funext k; simp [Z]
              rwa [heq] at hadd
            · -- Subcase B: Both `{r₀, r₁}` and `{c₀, c₁}` are bases of `ℂ²`!
              -- Pick `v₁ ∈ ℂ²` with `r₀ᵀ v₁ = 1, r₁ᵀ v₁ = 0`.
              let detR : ℂ := B₀ 2 0 * B₁ 2 1 - B₀ 2 1 * B₁ 2 0
              have hdetR : detR ≠ 0 := hrow_dep
              let v10 : ℂ := B₁ 2 1 / detR
              let v11 : ℂ := -B₁ 2 0 / detR
              have hr0_v1 : B₀ 2 0 * v10 + B₀ 2 1 * v11 = 1 := by
                simp only [v10, v11]; field_simp [hdetR]; simp [detR]; ring
              have hr1_v1 : B₁ 2 0 * v10 + B₁ 2 1 * v11 = 0 := by
                simp only [v10, v11]; field_simp [hdetR]; ring
              -- Pick `u ∈ ℂ²` with `uᵀ v₁ = 1`, `uᵀ c₀ ≠ 0`, `uᵀ c₁ ≠ 0`!
              -- Note `v₁ ≠ 0` (since `r₀ᵀ v₁ = 1`), so pick `u₀` with `u₀ᵀ v₁ = 1` and `w ≠ 0` with `wᵀ v₁ = 0`.
              have hv1_ne : v10 ≠ 0 ∨ v11 ≠ 0 := by
                by_contra h; push Not at h
                rw [h.1, h.2] at hr0_v1; norm_num at hr0_v1
              have hex_u : ∃ u0 u1 : ℂ, u0 * v10 + u1 * v11 = 1 ∧
                  u0 * B₀ 0 2 + u1 * B₀ 1 2 ≠ 0 ∧ u0 * B₁ 0 2 + u1 * B₁ 1 2 ≠ 0 := by
                -- Parametrize the affine line `u(t) = u₀ + t • w` where `u₀ᵀ v₁ = 1` and `w = (-v11, v10)`.
                obtain ⟨u00, u01, hu0⟩ : ∃ a b : ℂ, a * v10 + b * v11 = 1 := by
                  rcases hv1_ne with h | h
                  · exact ⟨v10⁻¹, 0, by simp [inv_mul_cancel₀ h]⟩
                  · exact ⟨0, v11⁻¹, by simp [inv_mul_cancel₀ h]⟩
                let p0 : ℂ[X] := C (u00 * B₀ 0 2 + u01 * B₀ 1 2) + C (-v11 * B₀ 0 2 + v10 * B₀ 1 2) * X
                let p1 : ℂ[X] := C (u00 * B₁ 0 2 + u01 * B₁ 1 2) + C (-v11 * B₁ 0 2 + v10 * B₁ 1 2) * X
                have hp0_ne : p0 ≠ 0 := by
                  intro h
                  have hc0 : u00 * B₀ 0 2 + u01 * B₀ 1 2 = 0 := by
                    have := congrArg (fun q => q.coeff 0) h
                    simpa [p0, Polynomial.coeff_C, Polynomial.coeff_X] using this
                  have hc1 : -v11 * B₀ 0 2 + v10 * B₀ 1 2 = 0 := by
                    have := congrArg (fun q => q.coeff 1) h
                    simpa [p0, Polynomial.coeff_C, Polynomial.coeff_X] using this
                  have hB00 : B₀ 0 2 = 0 := by linear_combination v10 * hc0 - u01 * hc1 - B₀ 0 2 * hu0
                  have hB01 : B₀ 1 2 = 0 := by linear_combination v11 * hc0 + u00 * hc1 - B₀ 1 2 * hu0
                  exact hcol_dep (by simp [hB00, hB01])
                have hp1_ne : p1 ≠ 0 := by
                  intro h
                  have hc0 : u00 * B₁ 0 2 + u01 * B₁ 1 2 = 0 := by
                    have := congrArg (fun q => q.coeff 0) h
                    simpa [p1, Polynomial.coeff_C, Polynomial.coeff_X] using this
                  have hc1 : -v11 * B₁ 0 2 + v10 * B₁ 1 2 = 0 := by
                    have := congrArg (fun q => q.coeff 1) h
                    simpa [p1, Polynomial.coeff_C, Polynomial.coeff_X] using this
                  have hB10 : B₁ 0 2 = 0 := by linear_combination v10 * hc0 - u01 * hc1 - B₁ 0 2 * hu0
                  have hB11 : B₁ 1 2 = 0 := by linear_combination v11 * hc0 + u00 * hc1 - B₁ 1 2 * hu0
                  exact hcol_dep (by simp [hB10, hB11])
                have hprod_ne : p0 * p1 ≠ 0 := mul_ne_zero hp0_ne hp1_ne
                have hinf : ∃ t : ℂ, (p0 * p1).eval t ≠ 0 := by
                  by_contra hall; push Not at hall
                  have hsub : Set.univ ⊆ ((p0 * p1).roots.toFinset : Set ℂ) := by
                    intro t _; simp [Polynomial.mem_roots hprod_ne, hall t]
                  exact Set.infinite_univ ((Finset.finite_toSet _).subset hsub)
                rcases hinf with ⟨t, ht⟩
                simp only [Polynomial.eval_mul] at ht
                refine ⟨u00 - t * v11, u01 + t * v10, by linear_combination hu0, ?_, ?_⟩
                · intro h; apply ht; rw [mul_eq_zero]; left
                  simp only [p0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
                  linear_combination h
                · intro h; apply ht; rw [mul_eq_zero]; right
                  simp only [p1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
                  linear_combination h
              rcases hex_u with ⟨u0, u1, huv, hc0_ne, hc1_ne⟩
              let Q3 : Matrix (Fin 3) (Fin 3) ℂ := !![u1, v10, 0; -u0, v11, 0; 0, 0, 1]
              let P3 : Matrix (Fin 3) (Fin 3) ℂ := !![v11, -v10, 0; u0, u1, 0; 0, 0, 1]
              have hPQ : P3 * Q3 = 1 := by
                ext i j; fin_cases i <;> fin_cases j <;>
                  (simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [P3, Q3])
                all_goals (first | (ring; done) | linear_combination huv)
              have hQP : Q3 * P3 = 1 := by
                ext i j; fin_cases i <;> fin_cases j <;>
                  (simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [P3, Q3])
                all_goals (first | (ring; done) | linear_combination huv)
              -- Conjugate: `C₀ = P3 * B₀ * Q3`, `C₁ = P3 * B₁ * Q3`, and `P3 * diagRank 2 * Q3 = diagRank 2`!
              let C₀ := P3 * B₀ * Q3
              let C₁ := P3 * B₁ * Q3
              have hC0_22 : C₀ 2 2 = 0 := by
                simp only [C₀, Matrix.mul_apply, Fin.sum_univ_three]
                simp [P3, Q3, h0_22]
              have hC1_22 : C₁ 2 2 = 0 := by
                simp only [C₁, Matrix.mul_apply, Fin.sum_univ_three]
                simp [P3, Q3, h1_22]
              have hC0_21 : C₀ 2 1 = 1 := by
                simp only [C₀, Matrix.mul_apply, Fin.sum_univ_three]
                simp [P3, Q3]
                linear_combination hr0_v1
              have hC1_21 : C₁ 2 1 = 0 := by
                simp only [C₁, Matrix.mul_apply, Fin.sum_univ_three]
                simp [P3, Q3]
                linear_combination hr1_v1
              have hC0_12 : C₀ 1 2 ≠ 0 := by
                have : C₀ 1 2 = u0 * B₀ 0 2 + u1 * B₀ 1 2 := by
                  simp only [C₀, Matrix.mul_apply, Fin.sum_univ_three]
                  simp [P3, Q3]
                rw [this]; exact hc0_ne
              have hC1_12 : C₁ 1 2 ≠ 0 := by
                have : C₁ 1 2 = u0 * B₁ 0 2 + u1 * B₁ 1 2 := by
                  simp only [C₁, Matrix.mul_apply, Fin.sum_univ_three]
                  simp [P3, Q3]
                rw [this]; exact hc1_ne
              -- Now apply `exists_perturbation_rank_three` with `R_s = diag(X, 1, 1)` and
              -- `D₀ = diag(1, 0, 0)`, `D₁ = diag(r₀, 0, 0)`!
              set r₁ : ℂ := C₁ 1 2 / C₀ 1 2
              have hr1_ne0 : r₁ ≠ 0 := div_ne_zero hC1_12 hC0_12
              set r₀ : ℂ := if r₁ = 1 then 2 else 1
              have h01 : r₀ ≠ r₁ := by
                by_cases h : r₁ = 1
                · simp [r₀, h]
                · simp [r₀, h, Ne.symm h]
              have h02 : r₀ ≠ 0 := by
                by_cases h : r₁ = 1 <;> simp [r₀, h]
              let R_s : Matrix (Fin 3) (Fin 3) ℂ[X] := diagonal ![X, 1, 1]
              let M₀ : Matrix (Fin 3) (Fin 3) ℂ[X] := R_s * C₀.map C + diagonal ![1, 0, 0]
              let M₁ : Matrix (Fin 3) (Fin 3) ℂ[X] := R_s * C₁.map C + diagonal ![C r₀, 0, 0]
              have hM₀0 : M₀.map (Polynomial.eval 0) =
                  !![1, 0, 0; C₀ 1 0, C₀ 1 1, C₀ 1 2; C₀ 2 0, 1, 0] := by
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [M₀, R_s, Matrix.mul_apply, Fin.sum_univ_three, hC0_21, hC0_22]
              have hM₁0 : M₁.map (Polynomial.eval 0) =
                  !![r₀, 0, 0; C₁ 1 0, C₁ 1 1, C₁ 1 2; C₁ 2 0, 0, 0] := by
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [M₁, R_s, Matrix.mul_apply, Fin.sum_univ_three, hC1_21, hC1_22]
              have hdet0 : (M₀.map (Polynomial.eval 0)).det ≠ 0 := by
                rw [hM₀0]; simp [Matrix.det_fin_three, hC0_12]
              have hchar0 : ((M₀.map (Polynomial.eval 0))⁻¹ * (M₁.map (Polynomial.eval 0))).charpoly =
                  (X - C r₀) * (X - C r₁) * (X - C 0) := by
                apply Polynomial.funext
                intro z
                rw [← det_smul_one_sub_eq_eval_charpoly]
                have h1 : z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
                    (M₀.map (Polynomial.eval 0))⁻¹ * (M₁.map (Polynomial.eval 0)) =
                    (M₀.map (Polynomial.eval 0))⁻¹ *
                      (z • (M₀.map (Polynomial.eval 0)) - (M₁.map (Polynomial.eval 0))) := by
                  rw [Matrix.mul_sub, Matrix.mul_smul,
                    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0)]
                rw [h1, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hM₀0, hM₁0]
                simp [Matrix.det_fin_three, r₁]
                field_simp [hC0_12]
              obtain ⟨s, hs0, hrank3⟩ :=
                exists_perturbation_rank_three M₀ M₁ r₀ r₁ 0 h01 h02 hr1_ne0 hdet0 hchar0
              let Rinv : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![s⁻¹, 1, 1]
              have h3 := hasTripleRank_mul_left_right Rinv 1 hrank3
              have hRinv_mul : ∀ (Xmat : Matrix (Fin 3) (Fin 3) ℂ) (d : ℂ),
                  Rinv * ((R_s * Xmat.map C + diagonal ![C d, 0, 0]).map (Polynomial.eval s)) =
                  Xmat + diagonal ![s⁻¹ * d, 0, 0] := by
                intro Xmat d
                ext i j
                fin_cases i <;> fin_cases j <;>
                  simp [Rinv, R_s, Matrix.mul_apply, Fin.sum_univ_three] <;>
                  field_simp [hs0]
              have h3_eq : (fun k : Fin 3 => Rinv * ![M₀.map (Polynomial.eval s), M₁.map (Polynomial.eval s), 0] k * 1) =
                  ![C₀ + diagonal ![s⁻¹, 0, 0], C₁ + diagonal ![s⁻¹ * r₀, 0, 0], 0] := by
                funext k
                rw [Matrix.mul_one]
                fin_cases k
                · change Rinv * M₀.map (Polynomial.eval s) = C₀ + diagonal ![s⁻¹, 0, 0]
                  have := hRinv_mul C₀ 1
                  simpa [M₀] using this
                · change Rinv * M₁.map (Polynomial.eval s) = C₁ + diagonal ![s⁻¹ * r₀, 0, 0]
                  exact hRinv_mul C₁ r₀
                · simp
              rw [h3_eq] at h3
              have h2 := hasTripleRank_diag_two ![-s⁻¹, 0, 0] ![-(s⁻¹ * r₀), 0, 0] ![1, 1, 0]
                rfl rfl rfl
              have h5C : HasTripleRank 5 ![C₀, C₁, diagRank 2] := by
                have hadd := hasTripleRank_add h3 h2
                have heq : (fun k : Fin 3 =>
                    ![C₀ + diagonal ![s⁻¹, 0, 0], C₁ + diagonal ![s⁻¹ * r₀, 0, 0], 0] k +
                    ![diagonal ![-s⁻¹, 0, 0], diagonal ![-(s⁻¹ * r₀), 0, 0], diagonal ![1, 1, 0]] k) =
                    ![C₀, C₁, diagRank 2] := by
                  funext k; ext i j
                  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [diagRank]
                rwa [heq] at hadd
              -- Conjugate back by `Q3` and `P3`!
              have hback := hasTripleRank_mul_left_right Q3 P3 h5C
              have hback_eq : (fun k : Fin 3 => Q3 * ![C₀, C₁, diagRank 2] k * P3) =
                  ![B₀, B₁, diagRank 2] := by
                funext k
                fin_cases k
                · change Q3 * C₀ * P3 = B₀
                  simp only [C₀]
                  calc Q3 * (P3 * B₀ * Q3) * P3 = (Q3 * P3) * B₀ * (Q3 * P3) := by simp only [Matrix.mul_assoc]
                    _ = B₀ := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
                · change Q3 * C₁ * P3 = B₁
                  simp only [C₁]
                  calc Q3 * (P3 * B₁ * Q3) * P3 = (Q3 * P3) * B₁ * (Q3 * P3) := by simp only [Matrix.mul_assoc]
                    _ = B₁ := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
                · change Q3 * diagRank 2 * P3 = diagRank 2
                  ext i j; fin_cases i <;> fin_cases j <;>
                    (simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [Q3, P3, diagRank])
                  all_goals (first | (ring; done) | linear_combination huv)
              rwa [hback_eq] at hback

/-- Every triple of `3 × 3` complex matrices has triple rank at most `5`. -/
lemma hasTripleRank_triple_le_five (A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    HasTripleRank 5 A := by
  -- Reduce arbitrary `A` to `r ≤ 2` via `exists_diag_rank_form (A 2)`.
  have hA_eq : A = ![A 0, A 1, A 2] := by funext k; fin_cases k <;> rfl
  rw [hA_eq]
  obtain ⟨P, Q, r, hP_det, hQ_det, hr3, hPMQ⟩ := exists_diag_rank_form (A 2)
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det)
  have hQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det)
  have hback : ∀ X₀ X₁ X₂ : Matrix (Fin 3) (Fin 3) ℂ,
      HasTripleRank 5 ![P * X₀ * Q, P * X₁ * Q, P * X₂ * Q] → HasTripleRank 5 ![X₀, X₁, X₂] := by
    intro X₀ X₁ X₂ h
    have hm := hasTripleRank_mul_left_right P⁻¹ Q⁻¹ h
    have heq : (fun k : Fin 3 => P⁻¹ * ![P * X₀ * Q, P * X₁ * Q, P * X₂ * Q] k * Q⁻¹) =
        ![X₀, X₁, X₂] := by
      funext k
      fin_cases k
      · calc P⁻¹ * (P * X₀ * Q) * Q⁻¹ = (P⁻¹ * P) * X₀ * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
          _ = X₀ := by rw [hPinv, hQinv, Matrix.one_mul, Matrix.mul_one]
      · calc P⁻¹ * (P * X₁ * Q) * Q⁻¹ = (P⁻¹ * P) * X₁ * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
          _ = X₁ := by rw [hPinv, hQinv, Matrix.one_mul, Matrix.mul_one]
      · calc P⁻¹ * (P * X₂ * Q) * Q⁻¹ = (P⁻¹ * P) * X₂ * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
          _ = X₂ := by rw [hPinv, hQinv, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at hm
  apply hback (A 0) (A 1) (A 2)
  rw [hPMQ]
  by_cases hr2 : r ≤ 2
  · exact hasTripleRank_triple_le_five_of_diagRank (P * A 0 * Q) (P * A 1 * Q) r hr2
  · have hr_eq : r = 3 := by omega
    subst hr_eq
    have hd3 : diagRank 3 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagRank]
    rw [hd3]
    set X₀ := P * A 0 * Q
    set X₁ := P * A 1 * Q
    have hdeg : X₀.charpoly.natDegree = 3 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root X₀.charpoly (by
      intro h; rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic X₀).ne_zero, hdeg] at h
      norm_num at h)
    have hdet0 : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - X₀).det = 0 := by
      rw [det_smul_one_sub_eq_eval_charpoly]; exact hlam
    set X₀' := X₀ - lam • 1
    have hdetX₀' : X₀'.det = 0 := by
      have hneg : X₀' = -(lam • 1 - X₀) := by simp [X₀']
      rw [hneg, Matrix.det_neg, Fintype.card_fin, hdet0, mul_zero]
    obtain ⟨P', Q', r', hP'_det, hQ'_det, hr'3, hP'Q'⟩ := exists_diag_rank_form X₀'
    have hr'2 : r' ≤ 2 := by
      by_contra hgt
      have hr'3' : r' = 3 := by omega
      subst hr'3'
      have hd3' : diagRank 3 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagRank]
      have hdet1 := congrArg Matrix.det hP'Q'
      rw [Matrix.det_mul, Matrix.det_mul, hdetX₀', hd3', Matrix.det_one] at hdet1
      simp at hdet1
    have h5' : HasTripleRank 5 ![P' * 1 * Q', P' * X₁ * Q', diagRank r'] :=
      hasTripleRank_triple_le_five_of_diagRank (P' * 1 * Q') (P' * X₁ * Q') r' hr'2
    rw [← hP'Q'] at h5'
    have hP'inv : P'⁻¹ * P' = 1 := Matrix.nonsing_inv_mul P' (isUnit_iff_ne_zero.mpr hP'_det)
    have hQ'inv : Q' * Q'⁻¹ = 1 := Matrix.mul_nonsing_inv Q' (isUnit_iff_ne_zero.mpr hQ'_det)
    have h5_swap : HasTripleRank 5 ![1, X₁, X₀'] := by
      have hm := hasTripleRank_mul_left_right P'⁻¹ Q'⁻¹ h5'
      have heq : (fun k : Fin 3 => P'⁻¹ * ![P' * 1 * Q', P' * X₁ * Q', P' * X₀' * Q'] k * Q'⁻¹) =
          ![1, X₁, X₀'] := by
        funext k
        fin_cases k
        · calc P'⁻¹ * (P' * 1 * Q') * Q'⁻¹ = (P'⁻¹ * P') * 1 * (Q' * Q'⁻¹) := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hP'inv, hQ'inv, Matrix.one_mul, Matrix.mul_one]
        · calc P'⁻¹ * (P' * X₁ * Q') * Q'⁻¹ = (P'⁻¹ * P') * X₁ * (Q' * Q'⁻¹) := by simp only [Matrix.mul_assoc]
            _ = X₁ := by rw [hP'inv, hQ'inv, Matrix.one_mul, Matrix.mul_one]
        · calc P'⁻¹ * (P' * X₀' * Q') * Q'⁻¹ = (P'⁻¹ * P') * X₀' * (Q' * Q'⁻¹) := by simp only [Matrix.mul_assoc]
            _ = X₀' := by rw [hP'inv, hQ'inv, Matrix.one_mul, Matrix.mul_one]
      rwa [heq] at hm
    let M_mix : Matrix (Fin 3) (Fin 3) ℂ := !![lam, 0, 1; 0, 1, 0; 1, 0, 0]
    have hmix := hasTripleRank_slice_mix M_mix h5_swap
    have heq : (fun k : Fin 3 => ∑ m : Fin 3, M_mix k m • ![1, X₁, X₀'] m) = ![X₀, X₁, 1] := by
      funext k
      fin_cases k <;> simp [M_mix, Fin.sum_univ_three, X₀']
    rwa [heq] at hmix

theorem cprank_le_five (T : Holor ℂ [3, 3, 3]) : T.cprank ≤ 5 := by
  have h := cprank_le_of_hasTripleRank (hasTripleRank_triple_le_five (slice T))
  rwa [ofSlices_slice] at h

end TensorRankThreeProof

/-- The maximal rank of a $3 \times 3 \times 3$ tensor is `5`. The upper bound is
[SMS10, Proposition 4.9(1)], a special case of `cprank_le_of_three_slices`; the lower bound is the
generic rank `isGenericRank_three_odd` at $p = 1$. -/
theorem isMaxRank_three : IsMaxRank [3, 3, 3] 5 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hTge⟩ := TensorRankThreeProof.exists_cprank_ge_five
    have hTle := TensorRankThreeProof.cprank_le_five T
    exact ⟨T, le_antisymm hTle hTge⟩
  · rintro r ⟨T, rfl⟩
    exact TensorRankThreeProof.cprank_le_five T

end Arxiv.Arxiv0805_3777
