# The projection onto the strictly upper blocks

Determinants on the strictly upper blocks are compared below between a similitude model over
`F` and its scalar extension to a cyclic étale algebra `L`. A basis compatible with the
extension exists for the whole matrix algebra, not for the strictly upper blocks alone. This
module therefore rewrites a determinant on an invariant subspace as a determinant on the whole
space.

## Linear algebra

Let `V` be a finite-dimensional vector space over a field `k`, and `A`, `B` complementary
subspaces (`IsCompl A B`).

- `det_eq_det_restrict_of_eq_self`: if `f` preserves `A` and fixes `B` pointwise, then
  `det f = det (f | A)`. The proof writes `V = A ⊔ B` and applies `det_restrict_sup` and
  `det_restrict_top` of the module
  `Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.DeterminantSplitting`; the factor of
  `B` is `det id = 1`.
- Let `π` be a projection onto `A` along `B` (`π x = x` on `A`, `π x = 0` on `B`) and `f` a
  map preserving `A`. `det_comp_proj_add_eq` gives `det (f ∘ π + (1 - π)) = det (f | A)`, and
  `det_id_sub_comp_proj_eq` gives `det (1 - f ∘ π) = det ((1 - f) | A)`. Both operators
  preserve `A`, agree there with `f` and with `1 - f`, and are the identity on `B`.
- `comp_proj_eq_proj_comp` (over any semiring): if `A ⊔ B` is the whole module and `f`
  preserves `A` and `B`, then `f ∘ π = π ∘ f`. Split `x = a + b`; both sides equal `f a`.

## The entrywise projection

Let `C` be a similitude model over a commutative ring `S`, with matrix algebra
`R = ∏_w M_n(B_w)`.

- `ringSupportProj Q` keeps the entries at the positions `(w, i, j)` satisfying `Q` and
  replaces the others by `0`. It is `S`-linear because `S` acts entrywise
  (`ring_smul_entry`); `ringSupportProj_apply` gives its entries.
- `ringSupportProj_mem`, `ringSupportProj_of_mem`, `ringSupportProj_of_mem_compl`: it takes
  values in `ringSupportSubmodule Q`, is the identity there, and vanishes on the matrices
  supported at the positions not satisfying `Q`. `isCompl_ringSupportSubmodule` says that
  these two support submodules are complementary.
- For a standard Levi shape `P`, `upperPositions P` are the positions in the strictly upper
  blocks, `ringUpperProj P` is the projection onto `ringUpperBlocks P 0`, and
  `ringNonUpperBlocks P` is its complement (`isCompl_ringUpperBlocks`).
- `ringConjLinear_mem_ringNonUpperBlocks`: conjugation by an invertible block-diagonal matrix
  `g` (with `g⁻¹` also block diagonal) preserves `ringNonUpperBlocks P`, since that submodule
  is itself a block support. Hence by `comp_proj_eq_proj_comp`,
  `ringConjLinear_ringUpperProj` gives `g · π(X) · g⁻¹ = π(g X g⁻¹)`.
