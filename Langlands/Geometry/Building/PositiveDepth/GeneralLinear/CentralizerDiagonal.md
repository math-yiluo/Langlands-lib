# `Z(F)_r` for `GL_N` with the diagonal torus

Module `Langlands.Geometry.Building.PositiveDepth.GeneralLinear.CentralizerDiagonal`, namespace
`Langlands.Geometry.Building.GeneralLinearPositiveDepth`.

`F` is a nonarchimedean local field, `K` its maximal unramified extension
(`inertiaFixedField F`) and, for a commutative group scheme `S` over `F` whose base change to
`K` is a torus, `minimalCongruentBasePoints F S _ r` is `S(F)_r`, the inverse image in `S(F)` of
the minimal congruent filtration `S(K)_r` (KP §13.5 and Corollary B.10.13; Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach*, 2023, `kaletha-prasad-2023-bruhat-tits-new-approach`).

## Declarations

- `map_minimalCongruentBasePoints_iso`: an isomorphism `e : S ≅ T` carries `S(F)_r` onto `T(F)_r`.
  Over `K` the base change of `e` carries `S(K)_r` onto `T(K)_r`
  (`minimalCongruentPoints_map_iso`), and extension of scalars commutes with `e`
  (`GaloisPointComparison.rationalExtend_map`); the inverse inclusion uses that `e` is a
  bijection on points (`DatumTransport.pointsEquiv`).
- `isTorus_centralizer_basedTransport`: for data `P' = P.basedTransport σ f h` whose maximal
  split torus is the diagonal torus, the centralizer `Z` is a torus: it represents the
  centralizer of the diagonal torus, as does `D` itself
  (`isRepresentedBy_torusCentralizer_diagTorus`), so `Z ≅ D`
  (`SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy`, `IsTorus.of_iso`).
- `centralizerDepthDiagonal` proves `CentralizerDepthDiagonal P σ f h r` for `r > 0`.
  The image of `Z(F)_r` in `GL_N(F)` is the set of diagonal matrices `diag(d)` with
  `ord (d_k - 1) ≥ ⌈r⌉`. [DiagonalDepth](DiagonalDepth.md)

## Proof of `centralizerDepthDiagonal`

Let `D = diagonalSplitTorus F N` be the split torus indexed by `ULift (Fin N)`. Let `e : D ≅ Z`
be the isomorphism of the two representatives of the centralizer of the diagonal torus, with
`e ≫ j' = diagTorus F N` (`isoOfIsRepresentedBy_hom_comp`). As `Z` is a torus,
`Z(F)_r = P'.minimalCongruentCentralizerPoints r` is `minimalCongruentBasePoints` of `Z`
(`minimalCongruentCentralizerPoints_eq_basePoints`), which is the image of `D(F)_r` under `e`
(`map_minimalCongruentBasePoints_iso`). So the image of `Z(F)_r` in `GL_N(F)` is the image of
`D(F)_r` under `diagTorus F N`, whose points are the diagonal matrices of their coordinates
(`toMatrixGL_map_diagTorus`, `toMatrixGL_map_torusPoint`).

By `mem_minimalCongruentBasePoints_splitTorus_iff`, a point of `D(F)` lies in `D(F)_r` exactly
when each coordinate lies in the principal unit group `U^⌈r⌉`. The proof translates this
condition using `Langlands.FML.mem_unitFiltration_iff_of_pos` and `mem_coordLattice`.
The natural ceiling agrees with the integer ceiling for `r ≥ 0`.
[SplitTorusCoordinates](../SplitTorusCoordinates.md)
