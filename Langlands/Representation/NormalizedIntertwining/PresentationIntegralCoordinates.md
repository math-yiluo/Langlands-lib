# Intertwining integrals in product coordinates

The standard integral in Mœglin–Waldspurger, §I.1, p. 607, integrates over
the target-side inversions of the Weyl representative. Here the quotient
measure is defined as the pushforward of the product of the additive
measures on those coordinates.

The map used to define the pushforward, insertion of the coordinates into
the rectangular radical followed by conjugation and the quotient map, is
continuous by the Library's `continuous_inversionQuotientPoint` (module
`InversionLeviAction`), hence measurable.

`IsIntertwiningIntegral.hasIntegral_coordinates` pulls each smooth scalar
test back along this measurable map. The integral of the pullback equals
the scalar integral against the pushforward. The test on the quotient
representative evaluates the source function at \(w^{-1}n(x)g\), after
using \(w^{-1}g\) as the evaluation point for the translated output in the
quotient formulation.
