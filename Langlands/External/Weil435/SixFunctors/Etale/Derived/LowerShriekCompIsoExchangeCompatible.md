# Lower Shriek Comp Iso Exchange Compatible

Module `Langlands.External.Weil435.SixFunctors.Etale.Derived.LowerShriekCompIsoExchangeCompatible`.

The composition isomorphism `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!` built from the chosen compactifications
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso`) is the inverse of
`AlgebraicGeometry.Etale.unboundedEtaleLowerShriekCompIso`
(`AlgebraicGeometry.Etale.CompactificationComparison.rightDerivedLowerShriekCompIso_eq_symm`). Hence the compactly supported
base change maps of two stacked cartesian squares and of their pasting are compatible with these
composition isomorphisms (`AlgebraicGeometry.Etale.CompactificationComparison.exchangeCompCompatible_of_paste_vert`), also
after transport along equalities `f ≫ g = h`
(`AlgebraicGeometry.Etale.CompactificationComparison.exchangeCompCompatible_of_eq`).

## Selected declarations

- `AlgebraicGeometry.Etale.CompactificationComparison.exchangeCompCompatible_of_paste_vert` (theorem)
- `AlgebraicGeometry.Etale.CompactificationComparison.exchangeCompCompatible_of_eq` (theorem)
- `AlgebraicGeometry.Etale.CompactificationComparison.rightDerivedLowerShriekCompIso_eq_symm` (theorem)

## Source

Adapted from [formal-arithmetic-geometry/weil-conjectures](https://github.com/formal-arithmetic-geometry/weil-conjectures/blob/87f502c3c4df317abcd36def111a6a5e41bb1cd3/WeilConjectures/SixFunctors/Etale/Derived/LowerShriekCompIsoExchangeCompatible.lean) at `87f502c3c4df317abcd36def111a6a5e41bb1cd3`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
