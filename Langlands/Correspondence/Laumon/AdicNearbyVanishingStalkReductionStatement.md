# The adic nearby and vanishing stalks from the finite levels

`AdicNearbyVanishingStalkReductionStatement` is the implication from
`FiniteNearbyVanishingStalkActionStatement` to `AdicNearbyVanishingStalkStatement`
at the same universe. Both propositions are defined in `NearbyCycleContinuity`.
The premise asserts finiteness and arithmetic continuity of the nearby and vanishing
stalk cohomology on finite-type charts over a finite field, with finite discrete
coefficients in which the characteristic of the field is invertible. It also supplies
a compatible system of maps on the vanishing cycles for each chart.

The conclusion uses the integral and rational coefficients of the adic stalk assertion.
For integral models of the inputs, the stalk cohomology is a finitely generated module
over the global sections of the condensed integers of the coefficient field. At the
rational level, the arithmetic stalk actions are continuous representations defined
over finite extensions of `ℚ_ℓ`. For the vanishing stalks the same system can be used at
the finite and rational levels.

This implication formalizes the passage from the finite to the adic levels described
in `NearbyCycleContinuity.md`, in the section “The integral and rational levels”. The
integral clause uses derived completeness and finiteness of the reduced cohomology.
The rational clauses use coefficient comparisons at an integral model and continuity
at each finite level. Laumon uses the resulting arithmetic vanishing stalks in
*Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*,
Publ. Math. IHÉS 65 (1987), p. 163, (2.4.2.2)–(2.4.2.3).
