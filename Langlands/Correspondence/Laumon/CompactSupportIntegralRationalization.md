# Rationalization of condensed integral compactly supported cohomology

`integralConstructibleToPadicAlgCl` extends scalars on bounded constructible
complexes from the ring of integers `𝒪_E` of a finite subextension `E` of
`ℚ̄_ℓ`, first to `E` and then to `ℚ̄_ℓ`. The coefficients in these categories
are the corresponding condensed rings.

`compactSupportIntegralRationalizationIso` commutes this composite with the
compactly supported direct image attached to a compactification. It composes
the compactification comparison for `𝒪_E → E` with that for `E → ℚ̄_ℓ`.
This applies to a morphism between separated finite-type schemes over a field
of positive characteristic different from ℓ.

At a separably closed point, `exists_integralPointFiberFreeModel` applies the
perfectness theorem for `pointFiberFunctorIntegral`. The module category uses
the universe-sized copy of `𝒪_E` given by `Shrink`. The ring equivalence
with `𝒪_E` transfers the local ring structure. A perfect complex over this
local ring has a strictly bounded, termwise finite free representative.

`integralPointFiberRationalModelIso` takes any cochain representative of
the integral point fibre. It identifies the rational point fibre of the
rationalized complex with the termwise scalar extension of the representative,
viewed in the derived category. It uses
`pointFiberFunctorIntegralExtendScalarsIso` followed by the comparison
between derived and termwise scalar extension for the flat inclusion into
the universe lift of `ℚ̄_ℓ`. This rational point functor requires positive
characteristic different from ℓ.
