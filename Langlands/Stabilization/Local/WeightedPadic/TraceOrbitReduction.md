# Constructing the virtual orbits from tempered inducing families

The definitions `TraceOrbitReduction.orbit` and `TraceOrbitReduction.source`
convert one `TemperedInducingFamily` into the data of `TraceOrbits` for a
single index. The theorem `TraceOrbitReduction.assemble` constructs a full
collection with a common maximal split torus assuming
`InductionGenerationStatement` and `UniformTraceImageStatement`. Under those
same hypotheses `traceOrbits_of_induction` proves `TraceOrbitsStatement`,
including the assertions about all possible shift operators and all orbit
sources. These are conditional results. The representation-theoretic inputs
are stated in `InductionGeneration` and `UniformTraceImage`, which explain
their relation to Waldspurger's twisted Paley–Wiener theorem.

## A single orbit

Let $e$ identify the ambient height image with $\Lambda$. For the inducing
family $R$ let $Q$ be its Levi chart, $d$ its height coordinates, $\Gamma$
its lattice, and $z$ the image of the Levi origin. Let $q$ be
`projectLinear Q d e`. To produce its dual on imaginary tori, choose a real
basis integrally spanning $\Gamma$. Extend the values of $q$ on this basis
by real linearity. Induction on the integral span proves agreement with $q$
on $\Gamma$. Precomposition sends a form with periods in $2\pi\mathbb Z$
on $\Lambda$ to one with the same property on $\Gamma$. The resulting map
on quotients satisfies the phase identity by evaluation on representatives.

There is $y\in\Gamma$ with $q y=e(H(z))$, where $H$ is the ambient height.
Indeed the open height fibre through $z$ has positive Haar measure. The
Iwasawa measure identity in `Q.measures` gives a point $i(m)uk$ in this
fibre. Here $i$ is the Levi embedding. Measurability of the product map
follows from measurability of the projections and group multiplication,
using second countability of the ambient rational points. The radical has
zero height by `Weighted.twistedHeight_radical`. The compact subgroup lies
in the common rational norm kernel, so every rational character valuation
vanishes on $k$, and hence $H(k)=0$. Additivity now gives $H(i(m))=H(z)$.
The height of $m$ in coordinates $d$ works by `Weighted.leviHeightLinear_point`.

Choose such a lift and dual map. The vector at $\nu$ is
$$
  \operatorname{phase}(y,\nu)\, [R.\mathrm{ambient}(\nu),0].
$$
The bracket denotes `traceVector` with ambient twist zero. The realization
field of $R$ and `traceAt_zero` give the required formula with one term,
coefficient one and the original normalized action.

## Spanning and level support

Use the families supplied by `InductionGenerationStatement`. Removing the
phase by the opposite phase puts each of their ambient trace vectors at zero
in the orbit span $K$. Under the inclusion into distributions, the image of
$K$ therefore contains every tempered trace by the spanning hypothesis.
Injectivity gives membership of each corresponding trace vector at zero.
By `shift_induce` in `TraceOrbitTwist`, each shift preserves $K$. Applying
`shift_traceVector` puts all generators of the virtual space in $K$, so
$K$ is the whole space. For a fixed level, outside the exceptional finite
set supplied by generation, each ambient representative has zero fixed
space. Its vector and every scalar multiple belong to `withoutFixed`.

## Realizing a functional

Fix a level $H$ and take the single level $U$ from `UniformTraceImageStatement`.
Extend a qualifying functional $a$ to a linear form $b$ on distributions
by `LinearMap.exists_extend`. It vanishes on the required traces by the
level condition at twist zero. To verify the induction tests, first rewrite
the polynomial on each orbit as a sum over the finite support of its
coefficients. It belongs to `phaseSpan`. A translation by $t$, a dual
pullback $r$ for a lattice map $p$, and multiplication by the phase of $w$
send a monomial with exponent $x$ to
$$
  \operatorname{phase}(x,t)\,\operatorname{phase}(w+p x,\cdot).
$$
Thus each operation preserves polynomiality by span induction. In particular
we may remove the phase of $y$ to obtain polynomiality on the original
ambient family. Another span induction, this time on `inducedFamilySpan`,
proves the tests on all irreducible inducing data.

The uniform image hypothesis supplies a $U$-biinvariant test whose values
on tempered traces equal those of $b$. They therefore agree on every
constructed orbit by scalar multiplication. Spanning gives agreement with
$a$ on the virtual space. The Levi charts have stayed fixed, so their
common maximal split torus and the factorizations through their embeddings
are inherited unchanged. Finally `shift_unique` identifies any proposed
twist action with `shift`, and `shift_induce` provides the required
compatibility for arbitrary orbit sources.
