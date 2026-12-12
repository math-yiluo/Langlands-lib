# Orbital integrals of functions with the traces of a central measure on `K`, from the density theorem and multipliers

Module: `Langlands.Representation.RealReductive.RegularizedMeasureOrbitalReductionStatement`,
namespace `Langlands.RealReductive`.

This file states an implication and does not prove it.

## Statement

`RegularizedMeasureOrbitalReductionStatement R`, for a real reductive group
`R : RealReductiveGroup 𝔸 G` and a measurable structure on `⊤ : Subgroup G` that is Borel
(instance arguments `[MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]`): if

1. `TemperedOrbitalSeparationStatement R` holds: for the real points of a connected reductive
   group, a Schwartz function on `⁰G` whose pairings with the regular characters of all
   irreducible tempered representations (with a given character of the split component)
   vanish has vanishing regular orbital integrals;
2. `KFiniteMultiplierLimitStatement R` holds (for that measurable structure): Casimir
   multipliers `α_j` act on traces through the infinitesimal character, and the
   regularizations `a_{α_j}` of `K`-finite densities on `K` and of bi-`K`-finite test
   functions tend to `a` as distributions;
3. `RegularOrbitalApproximationStatement R` holds: regular orbital integrals are limits of
   integrals against smooth functions `ϕ_n` that annihilate the test functions with vanishing
   regular orbital integrals, and on central functions `φ` on `K` the integrals against `ϕ_n`
   tend to `0` off the elliptic set and to `φ(k) / (m · det(1 − Ad(k) | 𝔭))` at `k ∈ K`,

then `RegularizedMeasureOrbitalStatement R` holds.

The universe parameters `u, v, w` are those of the three statements: `w` is the universe of the
Hilbert spaces of the representations in inputs 1 and 2 and in the conclusion.

## Source

Clozel–Labesse 2011 (*Orbital integrals and distributions*), Theorem 2.2 and the proof of
Lemma 3.2, for `θ = 1`: a test function with the traces of the measure `φ dk` on `K` has, after
regularization by Arthur multipliers, the same traces on tempered representations as the
regularized measure, so by the density theorem the same regular orbital integrals; the orbital
integrals of `φ dk` are those of Theorem 2.2.
