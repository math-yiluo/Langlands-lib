# Max–min of rational affine functions on a compact rational polyhedron

This module, in namespace `Langlands`, solves the finite max–min problem used
in the existence argument after Kaletha–Prasad Definition 13.4.2. The
polyhedron is `rationalPolyhedron A b` from `Langlands.Analysis.RationalPolyhedron`,
the subset of `n → ℝ` cut out by `A y ≤ b` for a rational matrix `A` and a
rational vector `b`. The functions are affine with rational coefficients,
`g_k y = β k + ∑ i, α k i * y i` for `k` in a finite nonempty index type `ι`.

## Results

- `mem_rationalPolyhedron_iff` restates membership row by row:
  `y ∈ rationalPolyhedron A b ↔ ∀ r, ∑ j, A r j * y j ≤ b r`, with the
  entries cast to `ℝ`.
- `mem_rationalPolyhedron_fromRows_iff` describes the piece of the polyhedron
  on which `g_k` is least. Append to `A` the rows `α k − α j` with right-hand
  sides `β j − β k` (`Matrix.fromRows`, `Sum.elim`). Then `y` lies in the
  enlarged polyhedron iff `y` lies in `rationalPolyhedron A b` and
  `g_k y ≤ g_j y` for every `j`. The row of `j` reads
  `∑ i, (α k i − α j i) y i ≤ β j − β k`, which rearranges to `g_k y ≤ g_j y`.
- `exists_ratCast_maxMin_rationalPolyhedron`: let the row type `m` and
  `ι` be finite, let `ι` be nonempty, and let `rationalPolyhedron A b` be
  nonempty and compact. Then there is `q : n → ℚ` whose cast lies in the
  polyhedron such that every `y` in the polyhedron has an index `k` with
  `g_k y ≤ g_j q` for all `j`. The conclusion is
  `min_k g_k y ≤ min_j g_j q`, written without a minimum.

## Proof of the max–min result

Let `P` be the polyhedron and `Q_k` the piece of `g_k` described above. Each
`Q_k` is a rational polyhedron contained in `P`. It is closed by
`isClosed_rationalPolyhedron`, so it is compact as a closed subset of the
compact set `P`.

1. On each nonempty piece `Q_k`,
   `exists_ratCast_isMaxOn_rationalPolyhedron` gives a rational point
   `q_k ∈ Q_k` maximizing the continuous linear functional
   `y ↦ ∑ i, α k i * y i` on `Q_k`. The proof builds this functional with
   `LinearMap.toContinuousLinearMap`. Adding the constant `β k` shows that
   `q_k` also maximizes `g_k` on `Q_k`. The choice is made with `choose!`.
2. Every `y ∈ P` lies in some piece: choose `k` minimizing `g_k y` over the
   finite index type (`Finset.exists_min_image`). In particular the set `K`
   of indices with a nonempty piece is nonempty, because `P` is nonempty.
3. Choose `k₀ ∈ K` maximizing `g_k (q_k)` over `K` (`Finset.exists_max_image`)
   and put `q = q_{k₀}`. Then `q ∈ Q_{k₀} ⊆ P`.
4. Given `y ∈ P`, take a piece `Q_k` containing `y`, so `k ∈ K`. For every
   `j` we get `g_k y ≤ g_k (q_k) ≤ g_{k₀} (q) ≤ g_j (q)`. The first step holds
   because `q_k` maximizes `g_k` on `Q_k`, the second by the choice of `k₀`,
   and the third because `q ∈ Q_{k₀}`.

## Provenance

The decomposition into the pieces `Q_k` and the choice of the best piece
follow the argument after Definition 13.4.2 in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), printed pp. 472–473 / PDF
pp. 503–504. There the pieces are the compact polyhedra
`C_i = {x ∈ C̄ | ψ_j(x) − ψ_i(x) ≥ 0 for all j}`, `c_i` is the maximum of
`ψ_i` on `C_i`, and a vertex of `C_j` with `c_j` maximal is optimal. This
module works in arbitrary rational coordinates and makes two points explicit.
Empty pieces are discarded rather than given a maximum. Rationality of the
maximizer comes from the rational extreme points of
`exists_ratCast_isMaxOn_rationalPolyhedron`, not from vertex enumeration.
The module mentions no affine roots. Its use for affine roots is in
`Langlands.Geometry.Building.KPOptimalPointExistenceProof`. No external code
is adapted.
