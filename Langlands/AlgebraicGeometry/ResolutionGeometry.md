# Resolution over the smooth locus

Kollár's *Resolution of singularities – Seattle lecture*, Theorem 36(2),
gives an isomorphism over the smooth locus. Clause (3) makes the inverse
image of the singular locus the support of a simple normal crossings
divisor. The support is nowhere dense, so the inverse image of the smooth
locus is dense. These two hypotheses give the Library's restriction and
density clauses for every smooth open subscheme.
[Theorem 36, arXiv:math/0508332v3, p. 25](https://arxiv.org/abs/math/0508332v3)

For a locally finitely presented morphism $f$, `SmoothLocusResolution f`
packages a scheme smooth over the base, its proper map to the source of $f$,
the isomorphism over the smooth locus of $f$, and density of the inverse
image of that locus.

For nested open subschemes $U \subseteq V \subseteq X$ and a morphism
$\pi \colon Y \to X$ that is an isomorphism over $V$,
`isIso_restrict_and_dense_preimage` identifies restriction over $U$ with
restriction of that isomorphism. If $U$ is dense in $X$, its preimage under the
open immersion $V \to X$ is dense in $V$. The restricted isomorphism carries
that dense subset back to a dense subset of $\pi^{-1}V$. When $\pi^{-1}V$ is
dense in $Y$, its inclusion carries the subset to a dense subset of $Y$.

`resolutionClauses_of_smoothLocus` uses invariance of the smooth locus under
open restriction to put every smooth open inside the smooth locus of the
original morphism. `SmoothLocusResolution.resolutionClauses` applies this
argument to the packaged data.
