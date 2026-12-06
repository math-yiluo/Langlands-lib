# The Galois cube of the pullback exchange of specialization cones

Let `v : X₁ ⟶ X₂` be a morphism of charts over `Spec A`, with strict-chart map
`c` and special-fibre map `cₛ`. Let `σ` be a Galois automorphism with
`(strictRingGalois σ).comp ι = ι`.

`chartPullbackConeExchange_galois` identifies the pullback exchange
`chartPullbackConeExchange` along the Galois automorphism of a strict chart
with `chartGaloisExchange`. The total-space map of the Galois automorphism is
an isomorphism (`isIso_strictChartGalois`), so this is an instance of
`chartPullbackConeExchange_eq_genExchange`.

`strictChartGaloisSquare` from `StrictChartGaloisExchange` is the commutative square formed by `c` and the
Galois automorphisms of the two strict charts.

`strictChartConeGaloisCube` states that, on the third vertices, two composites
of exchanges agree:

- the Galois exchange on `X₂`, pulled back along `cₛ`, followed by the cone
  pullback exchange `strictChartConePullbackExchange` along `c`;
- the cone pullback exchange along `c`, pulled back along the special-fibre
  Galois automorphism, followed by the Galois exchange on `X₁`.

The two composites are compared through the pullback comparisons
(`pullbackSquareComparison`) of the Galois square of the strict charts and of
the Galois square of their special fibres (`strictChartSpecialGaloisSquare`).
This is the compatibility of the pullback of the specialization triangles
along `c` with the arithmetic action.

The proof writes the two factorizations of the square of trait models of
`v` followed by the Galois automorphism. The composition law
`chartPullbackConeExchange_comp_hom₃` gives each composite as the exchange
along the pasted square. Two short lemmas in this module finish the proof:

- `compOfEq_hom_comp_pullbackSquareComparison`: the two composition
  isomorphisms of a commutative square of schemes differ by its pullback
  comparison.
- `cube_chase`: a diagram chase in an arbitrary category that compares the two
  factorizations through these faces.

Finally `chartPullbackConeExchange_galois` replaces the exchanges along the
Galois automorphisms by the Galois exchanges.
