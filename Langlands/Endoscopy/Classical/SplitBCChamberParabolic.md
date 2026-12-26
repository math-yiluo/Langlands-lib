# Chamber parabolic subgroups of p-adic `Sp_{2n}` and `SO_{2n+1}` with a standard Levi

Module `Langlands.Endoscopy.Classical.SplitBCChamberParabolic`.

## Mathematical content

Let `G = SplitBC.points b n F`, the matrix model of \(\mathrm{Sp}_{2n}(F)\) (`b = .sp`) or
\(\mathrm{SO}_{2n+1}(F)\) (`b = .oddSO`) over a p-adic field `F`, of size `N = SplitBC.size b n`,
with the anti-diagonal Gram matrix `SplitBC.gramUnit b n F`. For a set of cuts `c`, the
standard parabolic subgroup `SplitBC.standardParabolic F c` (module
`Langlands.Endoscopy.Classical.SplitBCJacquetCell`) is cut out by the monotone self-dual label
`SplitBC.cutLabel b c` of the coordinates: its Levi component `M_c` is block diagonal for the
level sets of the label.

The parabolic subgroups of `G` with Levi component `M_c` correspond to the chambers of the root
hyperplanes in \(\mathfrak a_{M_c}\) (J. Arthur, *The endoscopic classification of
representations: orthogonal and symplectic groups*, AMS Colloquium Publications 61 (2013),
§2.3, p. 80, the set \(\mathcal P(M)\)). A point of \(\mathfrak a_{M_c}\) off the root
hyperplanes is recorded here by an integer label of the coordinates that is constant on the
blocks of `M_c`, takes distinct values on distinct blocks, and is self-dual (the coordinate `x`
and its mirror `rev x` get opposite labels). The parabolic subgroup of its chamber is the
subgroup of matrices that are block upper triangular for the order of the label values. This
module constructs these subgroups and their Levi decompositions. It does not show that every
parabolic subgroup with Levi component `M_c` arises this way.

## Definitions

- `SplitBC.IsChamberLabel c lab`: `lab` is self-dual (`SelfDualBlocks.IsSelfDual lab`, i.e.
  `lab (rev x) = -lab x`) and `lab x = lab y ↔ cutLabel b c x = cutLabel b c y` for all
  coordinates. The predicate involves only the combinatorics of the labels.
- `SplitBC.labelParabolic F lab`, `SplitBC.labelLevi F lab`, `SplitBC.labelUnipotent F lab`:
  the subgroups of `G` of matrices `g` with, respectively, `g x y = 0` whenever
  `lab y < lab x`; `g x y = 0` whenever `lab x ≠ lab y`; and both `g x y = 0` whenever
  `lab y < lab x` and `g x y = δ_{xy}` whenever `lab x = lab y`. They are the preimages in `G`
  of the weight-block subgroups `blockParabolicSubgroup`, `blockLeviSubgroup` and
  `blockUnipotentSubgroup` of `GL_N(F)` (module `Langlands.GroupScheme.Dynamic.GeneralLinear`)
  for the weight `x ↦ -lab x`; the membership lemmas `mem_labelParabolic_iff`,
  `mem_labelLevi_iff`, `mem_labelUnipotent_iff` restate them with the label conditions
  `IsUpper`, `IsBlockDiagonal` and `IsUnitDiagonal` of `SelfDualBlocks`.
- `SplitBC.chamberParabolic F c lab h`, for `h : IsChamberLabel c lab`: the
  `GenericIntertwining.LeviParabolic` of the standard Levi `(standardParabolic F c).M` with
  parabolic subgroup `labelParabolic F lab` and unipotent radical `labelUnipotent F lab`.

## Results

- `blockSemidirectDecomposition`: for any finite index type and any weight `e`, the block
  parabolic subgroup of `GL` is the semidirect product of the block Levi subgroup and the block
  unipotent subgroup (`Aubert.General.IsSemidirectDecomposition`). The block diagonal part
  `blockLeviProjection` gives the factorization `p = m · (m⁻¹ p)`; the block unipotent subgroup
  is normal because the block diagonal part is multiplicative on block upper triangular
  matrices (`blockDiagonalPart_mul`).
- `factorClosed_blockLeviSubgroup_neg`: for a self-dual label, if `a` is block diagonal, `u` is
  block unipotent and `a u ∈ G`, then `a ∈ G`. The proof applies
  `CellCriteria.factorClosed_of_fixed` to the involution `g ↦ J⁻¹ (gᵀ)⁻¹ J` of `GL_N`, whose
  fixed points cut by the determinant condition are `G` (`SplitBC.mem_points_iff`): conjugation
  by the anti-diagonal `J` reverses the order of a self-dual label, so the involution preserves
  both block subgroups, and block unipotent matrices have determinant one.
- `labelSemidirect`: for a self-dual label, `labelParabolic F lab` is the semidirect product of
  `labelLevi F lab` and `labelUnipotent F lab`, by `CellCriteria.semidirect_comap`.
- `isClosed_labelUnipotent`: `labelUnipotent F lab` is closed in `G`.
- `labelLevi_eq`: for a chamber label, `labelLevi F lab = (standardParabolic F c).M`.
- `chamberParabolic_cutLabel`: the label `cutLabel b c` gives the standard parabolic subgroup:
  `chamberParabolic F c (cutLabel b c) _ = (standardParabolic F c).toLevi`.

## Conventions

The order convention is that of `SelfDualBlocks.IsUpper`: entries below the label blocks vanish,
so a monotone label gives block upper triangular matrices, and the label `cutLabel b c`, which
increases along the coordinates, gives the standard upper parabolic subgroup. The weight-block
subgroups of `Langlands.GroupScheme.Dynamic.GeneralLinear` use the opposite convention (entries
`(i, j)` with `e i < e j` vanish), hence the weight `x ↦ -lab x` in the definitions.
