# Regular spherical matching on unramified unitary charts

`unitaryRegularSphericalFundamentalLemma` proves
[`UnitaryRegularSphericalFundamentalLemma`](UnitaryRegularFundamentalLemma.md).
Let \(p\) be a rational prime unramified in the CM field \(K\), and let `c` be a
standard chart at \(p\). For every spherical base change `B` on `c` and every
linear spherical Hecke function `φ`, the pair `B.hom φ`, `φ` satisfies
`UnitaryRegularStableMatching c (B.hom φ) φ`.

The proof applies
[`unitaryRegularSphericalFundamentalLemmaOfUniform`](UnitaryRegularSphericalFundamentalLemmaOfUniformProof.md)
to [`unramifiedSimilitudeRegularFundamentalLemma`](../../BaseChange/Unitary/SimilitudeRegularFundamentalLemmaProof.md).
The relative theorem ranges over every characteristic-zero nonarchimedean local
field and every positive rank in universe zero. In particular it applies at each
completion of the totally real field above \(p\), for both split and field
quadratic coefficients. The [chart comparison](UnitaryRegularFundamentalLemmaOfCoreProof.md)
uses the Satake identity of `B` to combine these local identities and restricts
to the groups with multiplier one. The relative unit theorem supplies the unit
premise of that comparison.

For each regular semisimple element, the conclusion gives finite families of
ordinary and twisted class representatives. With the prescribed level volumes
and compatible centralizer measures, the orbit functions are integrable and
the stable sums agree. The ordinary sum vanishes if the twisted norm fibre is
empty. These conclusions also apply to nonelliptic regular elements.
