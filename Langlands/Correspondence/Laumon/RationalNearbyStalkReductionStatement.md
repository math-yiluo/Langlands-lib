# Rational nearby stalks from the finite levels

`RationalNearbyStalkReductionStatement` assumes `FiniteNearbyVanishingStalkActionStatement`.
It concludes the rational nearby-cycle clause of `AdicNearbyVanishingStalkStatement` in
`NearbyCycleContinuity`. Let `k` be a finite field, let `f : X ⟶ Spec (endRing k)` be locally
of finite type and quasi-compact, and let `ℓ` be a prime different from `ringChar k`.
For each rational point `x₀` over the closed point and every bounded constructible
`ℚ̄_ℓ`-complex `K` on `X`, the proposition concerns `Hⁿ` of the nearby stalk at the lift
`rationalStrictChartPoint x₀ hx₀` in every integer degree. With the arithmetic action given by
`rationalNearbyStalkAction`, this module satisfies `IsContinuousFiniteModelStalk`.
This means it is equivalent, compatibly with the actions and scalar identification
`ℚ̄_ℓ ≅ Γ ℚ̲̄_ℓ`, to a finite-dimensional continuous `ℓ`-adic representation defined
over a finite extension of `ℚ_ℓ`.

The implication isolates the rational nearby-cycle argument in the section “The integral and
rational levels” of `NearbyCycleContinuity.md`. An integral model of `K` over `𝒪_L` gives a
finitely generated integral stalk by the integral clause of the reduction from the finite levels.
The rationalization comparisons for nearby cycles and scalar extension on sections of the
separably closed point give a spanning image in the rational stalk. Equivariance identifies
congruence fibres on the integral stalk with preimages of fibres at the finite levels.
Their openness gives continuity on the rational representation, and compactness of the
arithmetic Galois group then gives a model over a finite extension.

Laumon's local Fourier transforms use the analogous vanishing-cycle stalk representations
in (2.4.2.2)–(2.4.2.3) of *Transformation de Fourier, constantes d’équations fonctionnelles
et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), p. 163. The implication here uses the
nearby-cycle part of the Library's integral and rational comparison.
