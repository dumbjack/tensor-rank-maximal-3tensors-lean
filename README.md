# Maximal Complex CP Rank of 3-Tensors in Lean 4

## Overview & Original Problem
This repository provides a unified, modular Lean 4 / Mathlib formalization of four foundational theorems on the **maximal complex CP rank** of 3-tensors from S. Friedland (*On the generic and typical ranks of 3-tensors*, arXiv:0805.3777, *Linear Algebra Appl.* 436, 2012) and Bruzda–Friedland–Życzkowski (2024):

1. **Square-slice upper bound** ($m, n \ge 3$): every complex $m \times n \times n$ tensor has CP rank at most $\lfloor (m + 1) n / 2 \rfloor$ ([BFZ24, (4.22)]; [AS79]).
2. **Exact maximal rank of $2 \times m \times n$ tensors** ($2 \le m \le n$): $\operatorname{mrank}(2, m, n) = m + \min(m, \lfloor n / 2 \rfloor)$ ([Fri12, (5.13)]; [BFZ24, (4.9)]).
3. **Exact maximal rank of $3 \times 3 \times 3$ tensors**: $\operatorname{mrank}(3, 3, 3) = 5$ ([SMS10, Proposition 4.9(1)]; [Str83]).
4. **Exact maximal rank of near-full $m \times n \times (mn - u)$ tensors** ($3 \le m \le n$, $u \le \min(4, m)$): $\operatorname{mrank}(m, n, mn - u) = mn - \lceil u / 2 \rceil$ ([BFZ24, (4.24)]; [AS79]).

## Formalized Statement(s)
All four target declarations and the shared definition `IsMaxRank` are adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b/FormalConjectures/Arxiv/0805.3777/TensorRank.lean) (commit `da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b`), with the namespace canonicalized from `Arxiv.«0805.3777»` to `Arxiv.Arxiv0805_3777` so every declaration name consists of canonical Lean identifier components accepted by `leanexport` / Palomar Comparator:
- `Arxiv.Arxiv0805_3777.cprank_le_of_square_slices`
- `Arxiv.Arxiv0805_3777.isMaxRank_two`
- `Arxiv.Arxiv0805_3777.isMaxRank_three`
- `Arxiv.Arxiv0805_3777.isMaxRank_of_le_min`
- Shared definition: `Arxiv.Arxiv0805_3777.IsMaxRank`

- **Scope**: Complete proofs of all four theorems (**0 `sorry` in `Solution.lean` and all `MaximalRank/*.lean` proof modules**; `Challenge.lean` intentionally retains the `sorry` placeholders for comparator statement verification).
- **Conditionality**: Unconditional, using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Sources & Existing Formalizations
- **Primary & Reference Literature**:
  - S. Friedland, *On the generic and typical ranks of 3-tensors*, Linear Algebra and its Applications **436** (2012), 478–497, https://doi.org/10.1016/j.laa.2011.05.008 (arXiv:0805.3777).
  - W. Bruzda, S. Friedland, K. Życzkowski, *Tensor rank and entanglement of pure quantum states*, Linear and Multilinear Algebra **72** (2024), arXiv:1912.06854.
  - M. D. Atkinson, N. M. Stephens, *On the maximal multiplicative complexity of a family of bilinear forms*, Linear Algebra and its Applications **27** (1979), 1–8.
  - T. Sumi, M. Miyazaki, T. Sakata, *On the maximal rank of 3-tensors*, Linear and Multilinear Algebra **58** (2010), arXiv:0909.2994.
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/Arxiv/0805.3777/TensorRank.lean` (commit `da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b`).
- **Existing Lean Formalizations**: No prior Palomar-registered or third-party Lean 4 formalizations of these four target theorems were found at commit `da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b`. This repository consolidates four individual `dumbjack` formalizations (`tensor-rank-square-slices-lean`, `tensor-rank-two-slices-lean`, `tensor-rank-three-lean`, `tensor-rank-near-full-lean`) into modular Lean 4 submodules for unified verification and Palomar registration.

## Proof Architecture
`Solution.lean` re-exports four independent proof modules under `MaximalRank/`:
1. `MaximalRank/Defs.lean`: shared `IsMaxRank` definition.
2. `MaximalRank/SquareSlices.lean`: proves `cprank_le_of_square_slices` via simultaneous matrix-slice reductions and rank-1 spanning bases.
3. `MaximalRank/TwoSlices.lean`: proves `isMaxRank_two` via Kronecker-style matrix-pencil reduction and explicit lower-bound witness tensors.
4. `MaximalRank/ThreeTensors.lean`: proves `isMaxRank_three` via Strassen's commutator rank inequality (lower bound $\ge 5$) and cubic-discriminant perturbation / simultaneous reduction (upper bound $\le 5$).
5. `MaximalRank/NearFull.lean`: proves `isMaxRank_of_le_min` via slice-space codimension reduction to $3 \times 3$ and $4 \times 4$ base cases and explicit maximal-rank witnesses.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`).
