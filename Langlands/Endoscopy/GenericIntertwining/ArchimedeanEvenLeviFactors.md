# Archimedean even orthogonal Levi subgroups as products, and Hilbert block models

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504, source `agikms-2410-13504-v3-pdf`), §2.5
"The case of classical groups", write a standard Levi subgroup of a classical group $G$ as
$$M = \mathrm{GL}_{n_1}(F)\times\cdots\times\mathrm{GL}_{n_r}(F)\times G_0,$$
with $G_0$ a classical group of the same type as $G$, and an irreducible representation of
$M$ as $\tau_1\boxtimes\cdots\boxtimes\tau_r\boxtimes\pi_0$.

This module proves both descriptions for the archimedean realizations of the even special
orthogonal groups $\mathrm{SO}_{2m+2}$ of the module
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalGroups`: the real groups
`specialReal m split` (the split group $\mathrm{SO}(m+1,m+1)$ for `split = true` and the
quasi-split group $\mathrm{SO}(m+2,m)$ for `split = false`) and the complex group
`specialComplex m`, realized as a real reductive group. It does for these groups what the
module `Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors` does for
$\mathrm{Sp}_{2n}$, $\mathrm{SO}_{2n+1}$ and the unitary groups, and it uses the general
results of that module (`subgroupCongrHom`, `exists_isHilbertBlockModel`,
`IsHilbertBlockModel`).

The flags treated are those with the labels `SplitBC.cutLabel .sp c.widen` for cuts
`c : EvenOrthogonal.Cuts m` (so `c.last ≤ m`); the residual factor is
$\mathrm{SO}_{2(m-c.\mathrm{last})+2}$ of the same form. Flags of the split groups whose last
block contains the middle coordinates (the cut $m+1$, as for the Siegel parabolic subgroups
with Levi $\mathrm{GL}_{m+1}$) are not treated in this module, nor are the full orthogonal
groups.

The group `evenSO k split K` consists of the matrices of determinant $1$ preserving the form
`evenGram k split K = monomial (evenPerm k split) 1` on the coordinates `Coord k` of size
$2k+2$; `evenPerm k true` is the reversal `Fin.revPerm`, and `evenPerm k false = pairPerm k`
is the reversal except on the two middle coordinates, which it fixes.

## Coordinates

* `size_residual`: `size .sp (m - c.last + 1) = size .sp (m + 1 - c.widen.last)`, both being
  $2(m-c.\mathrm{last})+2$.
* `resCoord c : Coord (m - c.last) ≃ Index .sp (m + 1 - c.widen.last)` is the identity on
  values (`resCoord_val`); the second type indexes the middle coordinates of the block
  decomposition `SplitBC.LeviBlocks` of the widened cuts.
* `resEquiv c K` is the multiplicative equivalence of the general linear groups of these two
  coordinate types given by reindexing along `resCoord c`, with `resEquiv_apply` (entries),
  `det_resEquiv` (determinant) and `continuous_resEquiv`, `continuous_resEquiv_symm`.
* `evenSwap c split` permutes the coordinates `LeviBlocks.Coord .sp c.widen` of the block
  decomposition: it exchanges the cells of a block and of its dual block and acts on the middle
  coordinates by `evenPerm (m - c.last) split`. `evenPerm_cellPos` proves
  `evenPerm m split (cellPos c.widen u) = cellPos c.widen (evenSwap c split u)`, using the
  formula `val_pairPerm` for the values of `pairPerm`.

## The form on block matrices

For an `RCLike` field `K`:

* `evenGram_eq`: `evenGram k split K = monomial (evenPerm k split) 1`.
* `twist_evenGram_apply`: the twist of `g` by the form, `SelfDualBlocks.twist (evenGram k split K) g`,
  has entry $(x,y)$ equal to the entry $(\mathrm{evenPerm}\,y, \mathrm{evenPerm}\,x)$ of
  $g^{-1}$.
* `mem_isometries_iff`: `g ∈ isometries J ↔ SelfDualBlocks.twist J g = g`.
* `twist_evenLeviHom`: the twist of the block matrix
  `LeviBlocks.leviHom .sp c.widen K (a, resEquiv c K h)` is the block matrix with the same
  blocks `a` and residual block the twist of `h` by the residual form
  `evenGram (m - c.last) split K`.
* `evenLeviHom_mem_iff`: this block matrix lies in `evenSO m split K` exactly when
  `h ∈ evenSO (m - c.last) split K`: the isometry condition reduces to the residual block by
  `twist_evenLeviHom`, and the determinant of the block matrix is that of its residual block
  (`LeviBlocks.det_leviHom`, `det_resEquiv`).
* `leviHom_blockUnits_even`: a block diagonal isometry `g` of the form is the block matrix of
  its own blocks and residual block, `leviHom (blockUnits g) = g`; its dual blocks are determined
  by its blocks.

## The block diagonal subgroup

* `evenLeviM m K split c` is the subgroup of `evenSO m split K` of the elements in the block
  diagonal subgroup `(shape (cutLabel .sp c.widen)).leviSubgroup K`; `evenLeviM_blockDiagonal`
  and `evenLeviM_blockDiagonal_inv` state that an element and its inverse are block diagonal
  for the labels.
* `evenLeviBlocks` sends an element to its blocks and its residual block (moved to
  `Coord (m - c.last)` by `resEquiv`), with `leviHom_evenLeviBlocks` (the block matrix of these
  is the element) and `evenLeviBlocks_snd_mem` (the residual block lies in
  `evenSO (m - c.last) split K`).
* `evenLeviMap` sends blocks and an element of the residual group to their block matrix, and
  `evenLeviBlocks_evenLeviMap` recovers them.
* `evenLeviBlockEquiv c split` is the resulting isomorphism of topological groups
  `(c.widen.Blocks K × evenSO (m - c.last) split K) ≃ₜ* evenLeviM m K split c`, where
  `c.widen.Blocks K = ∀ k : c.widen.ends, GL_{c.widen.width k}(K)`;
  `evenLeviBlockEquiv_apply` gives its value as the block matrix.

## A residual plane

When the residual group is $\mathrm{SO}(1,1)$ of the split form, the Library's flag pair has an
extra split direction on the residual plane (`ResidualPlane.direction` in
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanResidualPlane`), and its Levi subgroup is
described by `ResidualPlane.mem_levi_iff`: block diagonal and preserving both axes of the
plane.

* `fin_two_apply_of_ne`: a $2\times 2$ matrix $A$ with $A_{ij} = \mathrm{adj}(A)_{j',i'}$ for
  all $i,j$, where $'$ is the reversal of `Fin 2`, has both off-diagonal entries zero.
* `evenSO_plane_apply_of_ne`: the elements of `evenSO 0 true K` (the group $\mathrm{SO}(1,1)$
  for the antidiagonal form) are diagonal. For $\det h = 1$ the inverse of $h$ is its
  adjugate, and the isometry condition becomes the hypothesis of `fin_two_apply_of_ne`.
* `residual_eq_zero`: if the labels `cutLabel .sp c.widen` have a residual plane
  (`ResidualPlane`, exactly two coordinates of label $0$), then `m - c.last = 0`. All middle
  coordinates have label $0$ (`LeviBlocks.cutLabel_middlePos`) and they are distinct, so there
  are at most two of them.
* `preservesAxes_of_mem`: every element of `evenLeviM m K true c` preserves both axes of such a
  residual plane: the entries in question are off-diagonal entries of the residual block, which
  lies in $\mathrm{SO}(1,1)$.

## The Levi subgroup of the flag pair

Let `K` be an `RCLike` field with `IsModuleTopology ℝ (evenMat m K)`, `hp` the positivity
hypothesis of `evenModel`, and `hreal : split = false → ∀ a : K, star a = a` (the quasi-split
form is used over `ℝ` only).

* `specialFlag_leviSubgroup`: the Levi subgroup
  `(specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.leviSubgroup`
  equals `evenLeviM m K split c`. Without a residual plane of the split form the split part
  of the flag pair is scalar (`special_scalar`) and `FlagPair.mem_levi_iff_shape` applies; with
  one, `ResidualPlane.mem_levi_iff` applies together with `preservesAxes_of_mem`.
* `evenLeviEquiv c split hp hreal`: the isomorphism of topological groups
  `(c.widen.Blocks K × evenSO (m - c.last) split K) ≃ₜ*` that Levi subgroup, composed of
  `evenLeviBlockEquiv` and `subgroupCongrHom`; `evenLeviEquiv_apply` gives its value as the
  block matrix `LeviBlocks.leviHom .sp c.widen K (p.1, resEquiv c K p.2)`.

## Hilbert block models

* `specialReal_exists_isHilbertBlockModel`: every unitary irreducible Hilbert representation
  `π` of the Levi subgroup of `specialFlag m split ℝ _ (cutLabel .sp c.widen) _` has unitary
  irreducible Hilbert representations `τ k` of `GL_{c.widen.width k}(ℝ)` and `σ` of
  `evenSO (m - c.last) split ℝ` with
  `IsHilbertBlockModel _ _ (evenLeviEquiv c split _ _) π τ σ`.
* `specialComplex_exists_isHilbertBlockModel`: the same for `specialFlag m true ℂ _ _ _`, with
  blocks `GL_{c.widen.width k}(ℂ)` and residual group `evenSO (m - c.last) true ℂ`.

Both apply `exists_isHilbertBlockModel` with the irreducible subspace property of the primary
representations of `glReal`, `glComplex`, `specialReal` and `specialComplex`.
