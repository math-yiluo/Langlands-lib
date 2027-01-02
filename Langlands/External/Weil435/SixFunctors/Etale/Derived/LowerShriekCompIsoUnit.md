# Lower Shriek Comp Iso Unit

Module `Langlands.External.Weil435.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit`.

The composition isomorphisms `R(𝟙 ≫ b)_! ≅ R(𝟙)_! ⋙ Rb_!` and `R(a ≫ 𝟙)_! ≅ Ra_! ⋙ R(𝟙)_!`
of `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso` are, through the identity isomorphism
`R(𝟙)_! ≅ 𝟭` (`AlgebraicGeometry.Etale.rightDerivedLowerShriekIdIso`), the congruence
isomorphisms along `𝟙 ≫ b = b` and `a ≫ 𝟙 = a`. No finiteness assumption on the schemes is needed.

## Selected declarations

- `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar` (theorem)
- `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar_of_eq` (theorem)
- `AlgebraicGeometry.Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_eq_compactificationForgetSupports` (theorem)
- `AlgebraicGeometry.Etale.rightDerivedLowerStarCompIsoOfComp_id_hom_app` (theorem)
- `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_id_right_hom_app` (theorem)
- `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_id_left_hom_app` (theorem)

## Local dependencies

- `Langlands.External.Weil435.AlgebraicGeometry.ForgetSupportsComposition`
- `Langlands.External.Weil435.SixFunctors.Etale.Derived.LowerShriekCompIsoAssoc`

## Source

Adapted from [formal-arithmetic-geometry/weil-conjectures](https://github.com/formal-arithmetic-geometry/weil-conjectures/blob/87f502c3c4df317abcd36def111a6a5e41bb1cd3/WeilConjectures/SixFunctors/Etale/Derived/LowerShriekCompIsoUnit.lean) at `87f502c3c4df317abcd36def111a6a5e41bb1cd3`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
