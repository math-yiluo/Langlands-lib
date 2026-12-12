# Every central character has a Harish-Chandra parameter: the proof

The theorem `Langlands.RealReductive.harishChandraParameterExistence` proves
`HarishChandraParameterExistenceStatement`: for a finite-dimensional complex
Lie algebra `𝔤` and a split Cartan subalgebra `𝔥`, every algebra character
`χ : Z(𝔤) → ℂ` of the center of the universal enveloping algebra has some
`Λ ∈ 𝔥^*` with `IsHarishChandraParameter 𝔥 Λ χ`.

It applies `harishChandraParameterExistenceReduction`, the proof of
`HarishChandraParameterExistenceReductionStatement` (the Harish-Chandra
isomorphism with its Verma congruence implies the existence of parameters),
to `Langlands.Algebra.HarishChandra.harishChandraIsomorphism`, the proof of
`HarishChandraIsomorphismStatement`. Both are taken at the universe `u` of
`𝔤`.

The mathematics is in the reduction: by the Harish-Chandra isomorphism,
`χ` becomes a character of `reflectionInvariantSubalgebra 𝔥`, the invariants
in the symmetric algebra `S(𝔥)` of the finite group `rootReflectionGroup 𝔥`;
`S(𝔥)` is integral over them, so the character extends to
evaluation at a point `Λ ∈ 𝔥^*` (lying over and the weak Nullstellensatz),
and the Verma congruence of the isomorphism turns this into
`IsHarishChandraParameter 𝔥 Λ χ`. Knapp, *Representation Theory of Semisimple
Groups* (1986), Proposition 8.21, printed p. 224, proves the same statement
through the freeness of `S(𝔥)` over the invariants (Theorem 8.19) instead of
integrality.
