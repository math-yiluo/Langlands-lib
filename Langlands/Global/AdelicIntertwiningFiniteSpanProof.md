# Finite span of regular adelic intertwining values

`Langlands.Global.intertwiningFiniteSpan` proves `IntertwiningFiniteSpanStatement.{u}`.
For a fixed automorphic input `φ`, there is a regularity threshold `R₀` and a
finite family of automorphic forms on `V(𝔸)M'(F) \ G(𝔸)` whose complex span
contains `M(w, λ)φ` for every `R₀`-regular `λ`.
[Statement](AdelicIntertwiningContinuationReduction.md)

The proof applies `intertwiningFiniteSpan_of_uniformAutomorphy` to
`intertwiningUniformAutomorphy` and `parabolicHarishChandraFiniteness`.
Uniform automorphy supplies a threshold and one cofinite ideal of the
archimedean enveloping center that annihilates all infinite slices of the
outputs in that region. The reduction takes the maximum of this threshold
and the integrability threshold. Compact equivariance gives a common
finite-adelic level and a fixed span of archimedean compact orbit
coordinates. Parabolic Harish-Chandra finiteness then bounds the dimension
of the span of all regular outputs. The reduction chooses finitely many of
those outputs with the same span, so each generator is automorphic.
[Uniform automorphy](AdelicIntertwiningAutomorphyProof.md) ·
[Parabolic finiteness](../Automorphic/GroupSchemeHarishChandraFinitenessProof.md) ·
[Finite-span reduction](AdelicIntertwiningFiniteSpanReduction.md)

This implements the regular-parameter case of the lemma of Bernstein and
Lapid, *On the meromorphic continuation of Eisenstein series*,
J. Amer. Math. Soc. 37 (2024), §8.2, p. 222. The source uses a compact
idempotent for the same uniform compact bounds and uses the normalized Levi
restriction identity (6.5) in its argument for the common annihilator.
The journal PDF is registered as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`
with SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
[Journal article](https://doi.org/10.1090/jams/1020)
