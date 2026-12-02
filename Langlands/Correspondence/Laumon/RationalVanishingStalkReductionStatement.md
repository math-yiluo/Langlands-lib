# Rational vanishing stalks for a compatible system

`RationalVanishingStalkReductionStatement` states the rational vanishing-cycle clause of
`AdicNearbyVanishingStalkStatement` for a supplied system `S`. The hypotheses on `S` are
`S.IsSystem` and `IsFiniteVanishingStalkContinuous S`. The chart `f : X ⟶ Spec (endRing k)`
is locally of finite type and quasi-compact and `k` is finite. For every prime `ℓ` distinct
from `ringChar k`, every rational point `x₀` over the closed point and every bounded
constructible `ℚ̄_ℓ`-complex `K`, the proposition concerns the stalk cohomology in every
integer degree of the vanishing cycles of `K` at `rationalStrictChartPoint x₀ hx₀`.
The action defining `IsContinuousFiniteModelStalk` is the action of the whole arithmetic
Galois group through `rationalPointStalkAction` and `S.act`. The result specifies a
finite-dimensional continuous `ℓ`-adic representation defined over a finite extension of
`ℚ_ℓ` with the stated scalar and action compatibility.

The implication isolates the vanishing-cycle argument in the section “The integral and rational
levels” of `NearbyCycleContinuity.md`. After choosing a derived complete integral model,
`S.IsCoefficientCompatible` gives the invertible comparisons for reduction and rationalization
from the corresponding nearby-cycle comparisons. The finiteness of the reduced vanishing
stalks gives finite generation of the integral stalk by `derivedCompleteSectionsFinite`.
Its image spans the rational stalk by the section comparison at the separably closed point.
The system intertwines the action with these comparisons, and continuity of the finite
stalk actions gives openness of the integral orbit congruence classes. This yields continuity
on the rational representation. Compactness of the arithmetic Galois group then gives a model
over a finite extension.

Laumon uses degree-one vanishing-cycle stalks as arithmetic Galois representations in
(2.4.2.2)–(2.4.2.3) of *Transformation de Fourier, constantes d’équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), p. 163. The proposition gives the formal
comparison with finite-level stalks for all degrees of the chosen vanishing cycles.
