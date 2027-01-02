# Lower Shriek Comp Iso Assoc

Module `Langlands.External.Weil435.SixFunctors.Etale.Derived.LowerShriekCompIsoAssoc`.

For composable `f`, `g`, `h`, the two isomorphisms `R(f ≫ g ≫ h)_! ≅ Rf_! ⋙ Rg_! ⋙ Rh_!` built
from the composition isomorphisms `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso` agree
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_assoc_app`). No finiteness assumption on
the schemes is needed. The same holds up to the congruence isomorphisms
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_congr_assoc_app`).

## Selected declarations

- `AlgebraicGeometry.Etale.rightDerivedLowerShriekCongrIso_refl` (theorem)
- `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_assoc_app` (theorem)
- `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_congr_assoc_app` (theorem)

## Local dependencies

- `Langlands.External.Weil435.SixFunctors.Etale.Derived.LowerShriekCompIsoExchangeCompatible`

## Source

Adapted from [formal-arithmetic-geometry/weil-conjectures](https://github.com/formal-arithmetic-geometry/weil-conjectures/blob/87f502c3c4df317abcd36def111a6a5e41bb1cd3/WeilConjectures/SixFunctors/Etale/Derived/LowerShriekCompIsoAssoc.lean) at `87f502c3c4df317abcd36def111a6a5e41bb1cd3`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
