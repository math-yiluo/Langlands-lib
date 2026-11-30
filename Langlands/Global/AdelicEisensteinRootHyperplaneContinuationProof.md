# Eisenstein continuation with root-hyperplane poles

`Langlands.Global.eisensteinRootHyperplaneContinuation` proves
`Langlands.Global.EisensteinRootHyperplaneContinuationStatement` over number fields.
It constructs one pointwise meromorphic continuation on a common domain, with agreement
throughout a sufficiently regular region. In each linear coordinate system and at each
center, a single finite set of unipotent roots, exponent, and open neighborhood serve
all adelic evaluation points. This is the pointwise form of Bernstein–Lapid,
Theorem 2.3 (1), (6), p. 191, and the Corollary of §8.6, pp. 225–226.

The proof combines `intertwiningFiniteSpan` and `intertwiningWeakMeromorphicContinuation`
to obtain a finite meromorphic expansion of the intertwining operators. The functional
equation, pointwise continuation of finite Eisenstein families, and generic injectivity
give the cocycle relation. `intertwiningInvertedRootExpansion_of_inputs` then uses the
elementary Weyl factorization to bound the coefficient poles by the inverted-root forms.

`intertwiningRestrictedCuspidalTestFromExpansion` extends agreement to the convex hull
of the source and reflected convergence regions. It places the sufficiently regular
restricted parameters in that hull and pulls back the pole directions to unipotent roots
of the inducing parabolic. `eisensteinCuspidalTestContinuedExpansionReduction` combines
this with standardization and the tested constant-term formula of Bernstein–Lapid
(6.18). `eisensteinCuspidalTestRootHyperplaneReduction` then obtains one local root
product clearing the poles of every norm-one Levi pairing of the constant terms.

`eisensteinRootHyperplaneContinuation_of_premises` applies this bound to the Fréchet
continuation `eisensteinMeromorphicContinuation`. For a compact subgroup in good
position, leading cuspidal injectivity and the Levi cusp-form majorants transfer the
clearing to continuous point evaluations on a common domain. To treat the given
maximal compact subgroup, the reduction uses right translation and a finite sum of
changes of inducing data with entire exponential coefficients. It intersects the
domains and neighborhoods and combines the finitely many root products by taking
the union of their root sets and the sum of their exponents.
