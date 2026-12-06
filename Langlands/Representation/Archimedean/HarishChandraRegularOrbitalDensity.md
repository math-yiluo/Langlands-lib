# Weak density of regular orbital integrals on groups of the Harish-Chandra class

`Langlands.Archimedean.HarishChandraRegularOrbitalDensityStatement.{uE,uH,uG}` is
Bouaziz (1994), Corollary 3.3.2(a), p. 582, for the whole group, which is a completely
invariant open set. Bouaziz states: "l'espace vectoriel engendré par les mesures
invariantes sur les orbites régulières est faiblement dense dans l'espace des distributions
invariantes."

## Statement

Let `E : Type uE` be a finite-dimensional real normed space, `H : Type uH`, and
`I : ModelWithCorners ℝ E H` boundaryless. Let `G : Type uG` be a Hausdorff, second
countable real Lie group modelled on `I`, with a Borel measurable structure. Suppose `G`
is of the Harish-Chandra class (`IsHarishChandraClass I`, Bouaziz §1.2, p. 576). Let `D` be
a complex linear functional on smooth compactly supported tests
`ManifoldTestFunction I G`. Suppose `D` is a conjugation-invariant distribution
(`IsConjugationInvariantDistribution I D`): it satisfies the continuity of
`ManifoldTestFunction.IsDistribution`, and `D (f ∘ (x ↦ g x g⁻¹)) = D f` for all `g` and `f`.
Let `f` be a test with `HasVanishingRegularOrbitalIntegrals I f`. This means that `f` has
integral zero against every measure that is finite on compact sets, invariant under inner
automorphisms, and carried by the conjugacy class of a regular semisimple element. Then
`D f = 0`.

## Relation to the source

Weak density of a subspace `S` of the invariant distributions means that its closure for
the topology of pointwise convergence on tests contains every invariant distribution. A
linear functional lies in the pointwise closure of the span of a family of linear
functionals exactly when it vanishes on their common kernel. The statement is this
formulation, with `S` the span of the invariant measures on regular orbits.
`IsInvariantOrbitalMeasure` and `IsRegularSemisimple` are explained in
`HarishChandraRegularOrbitalMeasure.md`.

Bouaziz obtains Corollary 3.3.2 as a consequence of his Theorems 3.2.1 and 3.3.1 on the
space of orbital integrals (p. 582). The statement records the conclusion of (a) only. Like
the source, it does not assume the centre of `G` compact.
