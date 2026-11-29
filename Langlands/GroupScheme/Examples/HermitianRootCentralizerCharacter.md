# A character of the centralizer of the split torus of the weighted Hermitian `SU_3`

Let `L/k` be a separable quadratic extension. Let `G = HermitianRoot.SchemeModel.groupScheme k L H w hw`
be the weighted Hermitian `SU_3` (middle index `Unit`), and let `j : Z ⟶ G` represent the
centralizer `torusCentralizer` of its split diagonal cocharacter `t ↦ diag(t, 1, t⁻¹)`. The
module `Langlands.GroupScheme.Examples.HermitianRootCentralizerTorus` identifies `Z_L` with
the diagonal torus of `SL_3` (`centralizerSplitIso`). This module takes the last diagonal entry
as a character `α` of `Z_L`. It computes `α` on points, its restriction to the split torus, and
its values at the scalar extensions of rational points of `Z`.

## Declarations

* `lastOffPivot`: the last index `Sum.inr (Sum.inr ())`, as an index away from the pivot
  `Sum.inl ()` of the diagonal torus.
* `centralizerCharacter hj`: the rational character `centralizerSplitIso hj` followed by the
  coordinate character `splitTorus.proj` at `lastOffPivot`. It is a character of
  `GaloisPointComparison.baseChanged k L Z`.
* `characterEval_centralizerCharacter`: on every test point `x` of `Z_L`, the value of
  `centralizerCharacter hj` is the last diagonal entry of the `SL_3` matrix of `x` under the base
  change of `j` and the splitting `splittingIso`.
* `baseChange_comp_centralizerSplitIso`: if `s : S ⟶ Z` and the character `e : S ⟶ G_m`
  satisfy `s ≫ j = e ≫ cocharacter`, then the base change of `s` followed by
  `centralizerSplitIso` is the base change of the character `e`, followed by `Gm.baseChangeIso`
  and the diagonal cocharacter `unitCochar L`.
* `characterRestrict_centralizerCharacter`: under the same hypothesis, the restriction of
  `centralizerCharacter hj` along the base change of `s` is the base change of the character
  `-e` of `S` (`rationalCharacters.baseChange`).
* `rationalMatrix_map_apply`: for a rational point `z` of `Z`, the matrix of `j(z)`
  (`rationalMatrix`) is the matrix in `SL_3(L)` of the scalar extension `z_L` under the base
  change of `j` and the splitting, evaluated in `L`.
* `rationalMatrix_map_eq_diagonal`: the matrix of `j(z)` is diagonal.
* `rationalMatrix_map_last`: its last diagonal entry is the value
  `rationalCharacterEval (centralizerCharacter hj) z_L`.

## Proofs

`characterEval_centralizerCharacter` rewrites the matrix through
`centralizerSplitIso_hom_comp` and `SpecialLinear.pointsEquiv_diagonalTorus`. This gives the
diagonal matrix `SpecialLinear.torusUnits` of the split-torus coordinates. Its entry at an index
away from the pivot is that coordinate (`SpecialLinear.torusWeights_val`), which is the value of
`splitTorus.proj` (`splitTorus.comp_proj`).

`baseChange_comp_centralizerSplitIso` composes both sides with the diagonal torus, which is a
monomorphism on points (`SpecialLinear.mono_diagonalTorus_hom`, `hom_ext_points`). There the
left side is the base change of `s ≫ j` followed by the splitting, and the right side is
`baseChange_cocharacter_splittingIso` applied after the base change of `e`.

For `characterRestrict_centralizerCharacter`, both characters are compared on every test point
(`rationalCharacters.ext_characterEval`). By `baseChange_comp_centralizerSplitIso`, the left
value is the last coordinate of `unitCochar L` at the base-changed value of `e`. By
`splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm`, the exponent of `unitCochar` at the last
index is `unitCocharCoord = -1`. The right value is the inverse of the value of the base change
of `e` (`characterEval_add`, `characterEval_zero`, `rationalCharacters.baseChange_toMul`).

`rationalMatrix_map_apply` combines `basePointsEquiv_rationalExtend` (module
`HermitianRootRationalSplitting`), `GaloisPointComparison.rationalExtend_map` and
`splittingIso_hom_points`. For `rationalMatrix_map_eq_diagonal`, the off-diagonal entries of
`SpecialLinear.torusUnits` vanish. `rationalMatrix_map_last` is
`characterEval_centralizerCharacter` together with `rationalCharacterEval_val`.

This is a derived construction from existing Library results, with no literature assertion of
its own. Mathematically, over `L` the centralizer of the split torus of the quasi-split `SU_3`
is the diagonal torus `{diag(x₁, x₂, x₃)}` of `SL_3`. In the coordinate `S ≅ G_m` given by `e`,
the character `x₃` restricts to `t ↦ t⁻¹`, that is, to `s ↦ e(s)⁻¹`. Its values at rational
points are the last diagonal entries of their unitary matrices.
