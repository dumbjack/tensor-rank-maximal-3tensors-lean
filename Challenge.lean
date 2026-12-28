module

public import Mathlib

/-!
# Maximal Complex CP Rank of 3-Tensors (arXiv:0805.3777)

Upstream: https://github.com/google-deepmind/formal-conjectures/blob/da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b/FormalConjectures/Arxiv/0805.3777/TensorRank.lean

Namespace canonicalized from `Arxiv.«0805.3777»` to `Arxiv.Arxiv0805_3777` for
Palomar / `leanexport` canonical Lean identifier compatibility; all four theorem
statements and `IsMaxRank` are otherwise verbatim from upstream.
-/

@[expose] public section

namespace Arxiv.Arxiv0805_3777

/--
`IsMaxRank ds r` says that `r` is the maximal rank of a complex tensor of format `ds`: every such
tensor has rank at most `r`, and some tensor has rank `r`.
-/
def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r

/-- Every complex $m \times n \times n$ tensor has rank at most
$\lfloor (m+1)n/2 \rfloor$ for $m,n \geq 3$ [BFZ24, (4.22)]. -/
theorem cprank_le_of_square_slices {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (T : Holor ℂ [m, n, n]) : T.cprank ≤ (m + 1) * n / 2 := by
  sorry

/-- The maximal rank of a $2 \times m \times n$ tensor is $m + \min(m, \lfloor n/2 \rfloor)$
[Fri12, (5.13)]; equivalently [BFZ24, (4.9)]. -/
theorem isMaxRank_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IsMaxRank [2, m, n] (m + min m (n / 2)) := by
  sorry

/-- The maximal rank of a $3 \times 3 \times 3$ tensor is `5`. The upper bound is
[SMS10, Proposition 4.9(1)], a special case of `cprank_le_of_three_slices`; the lower bound is the
generic rank `isGenericRank_three_odd` at $p = 1$. -/
theorem isMaxRank_three : IsMaxRank [3, 3, 3] 5 := by
  sorry

/-- For $u \leq \min(4, m)$ the maximal rank of an $m \times n \times (mn - u)$ tensor is
$mn - \lceil u/2 \rceil$ [BFZ24, (4.24)]. -/
theorem isMaxRank_of_le_min {m n u : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) (hu : u ≤ min 4 m) :
    IsMaxRank [m, n, m * n - u] (m * n - u ⌈/⌉ 2) := by
  sorry

end Arxiv.Arxiv0805_3777
