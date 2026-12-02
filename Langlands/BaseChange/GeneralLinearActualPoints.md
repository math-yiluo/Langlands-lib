# Actual rational points of `GL_N` and the matrix group

Lean module: `Langlands.BaseChange.GeneralLinearActualPoints`, namespace
`Langlands.BaseChange.GeneralLinearActual`. The module fixes the data with which the Library's
harmonic analysis on rational points of affine group schemes is applied to `GL_N`, and identifies
the height, the determinant character and the subgroup `G¹` with their matrix counterparts.

## Setting and data

`F` is a field with `[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]` and
`N : ℕ`.

- `G F N` is `GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)`, the general
  linear group scheme over `Spec F`.
- `isAffine_G`, `isConnectedReductive_G` (from
  `GroupScheme.GeneralLinear.isConnectedReductiveStatement`), `isAffineHom_G` and
  `locallyOfFiniteType_G` (from smoothness of a connected reductive group) are the hypotheses of
  the rational-point results; they are stated as theorems and used as local instances.
- `topology_G` is the rational-point topology `rationalPointTopology F (G F N).X`;
  `isTopologicalGroup_G` and `locallyCompactSpace_G` are the published
  `rationalPoint_isTopologicalGroup` and `rationalPoint_locallyCompactSpace`.
- `e F N : rationalPoints (G F N) ≃ₜ* GeneralLinear N F` is the published
  `GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv N F`; `e_apply` unfolds it to
  `GroupScheme.GeneralLinear.rationalPointsEquiv`.
- `ρ F N` is the identity matrix representation `𝟙 (G F N)`, and `isClosedSubgroup_ρ` says it is a
  closed embedding (`IsClosedSubgroup.of_iso` with the identity isomorphism).

## Results

- `rationalMatrix_ρ`: the matrix of `g` under `ρ F N` is `e F N g`, entry by entry from
  `MatrixRepresentation.rationalMatrix_apply_apply` and
  `GroupScheme.GeneralLinear.rationalPointsEquiv_apply_apply`.
- `entryNorm_eq_height_entryNorm`: for `N ≠ 0`, `entryNorm F N A` equals the entry norm
  `HarishChandraSchwartz.entryNorm A` taken in the normed field structure of the absolute value
  `LocalField.residueNormalizedAbsoluteValue F`; both are the largest absolute value of an entry.
- `rationalHeight_ρ`: for `N ≠ 0`, the height `HarishChandraSchwartz.rationalHeight (ρ F N) g`
  of the Library (the logarithm of the matrix norm `MatrixRepresentation.rationalMatrixNorm`,
  built from `HarishChandraSchwartz.glNorm`) equals `matrixHeight F N (e F N g)`.
- `rationalCharacterEval_determinant`: the rational character
  `GroupScheme.GeneralLinear.determinantCharacter` evaluated at `g` is `det (e F N g)`; the proof
  passes through `GroupScheme.GeneralLinear.characterEval_determinantCharacter` and
  `RingHom.map_det`.
- `rationalCharacterEval_zsmul`: evaluation of rational characters turns `m • χ` into the
  `m`-th power, by `map_zsmul` for `GroupScheme.rationalCharacterEvalHom`.
- `determinantNorm_e`: `JacquetLanglands.determinantNorm F N (e F N g)` equals
  `Plancherel.fieldNormUnits F` applied to the value of the determinant character at `g`.
- `mem_rationalCommonNormKernel_iff`: `g` lies in `Plancherel.rationalCommonNormKernel (G F N)`,
  the intersection of the kernels of `|χ|` over all rational characters `χ` (Waldspurger's `G¹`),
  exactly when `|det (e F N g)| = 1`. Every rational character of `GL_N` is an integer multiple of
  the determinant character (`GroupScheme.GeneralLinear.rationalCharacter_eq_zsmul_determinant`),
  so the condition for the determinant implies it for all characters.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), 235–333, literature ID `waldspurger-2003-plancherel`: I.1,
printed p. 239 (`G¹ = ⋂_χ Ker |χ|_F`), and printed p. 242 (the height `σ` defined by an
embedding into `GL_n`; here the embedding is the identity).
