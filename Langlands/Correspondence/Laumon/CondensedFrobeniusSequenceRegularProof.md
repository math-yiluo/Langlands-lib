# The regular-module and locally finitely presented Frobenius sequences

`Langlands.Henniart.Laumon.condensedFrobeniusSequenceRegular` proves
[CondensedFrobeniusSequenceRegularStatement](CondensedFrobeniusSequenceRegular.md).
It combines the [invariants unit isomorphism](GeometricFiberFrobeniusRegularSections.md),
the [epimorphism of the difference](GeometricFiberFrobeniusRegularDifference.md),
and [acyclicity under the integral geometric-fibre projection](../../AlgebraicGeometry/CondensedRegularModuleIntegralPushforward.md).
The theorem `frobeniusSequence_geometricFiberProj_iff` identifies these
conditions with the three fields of the Frobenius property.

`condensedFrobeniusSequenceLocallyFinitelyPresented` then applies the
[pullback locality and finite free reduction](CondensedFrobeniusSequenceLocallyFinitelyPresentedOfRegular.md)
to prove `CondensedFrobeniusSequenceLocallyFinitelyPresentedStatement`. It
applies to locally finitely presented condensed modules on a separated
finite-type scheme over the finite field with \(\ell\) away from the
characteristic.
