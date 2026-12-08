# Meromorphy of the Borel constant term of the continued Kazhdan–Patterson Eisenstein series

`KPContinuedConstantTermMeromorphyStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermReduction`) asserts that for
every continuation `Eis` of the Eisenstein series of Kazhdan and Patterson on the
Hilbert-symbol cover of \(\mathrm{GL}_r(\mathbb A_K)\), with common domain \(U\), the Borel
constant term \(\nu \mapsto\) `borelConstantTerm (Eis ν f) g` is meromorphic on \(U\), for
every section \(f\) and every point \(g\) of the cover.

This module proves

```
KPContinuedConstantTermMeromorphyReductionStatement :
  KPCoverSmoothSectionsStatement.{u} → KPContinuedConstantTermMeromorphyStatement.{u}
```

by `kpContinuedConstantTermMeromorphy_of_smoothSections`. The hypothesis
`KPCoverSmoothSectionsStatement` (module
`Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance`) is the conjunction of four
statements for the smooth finite-level sections on the Hilbert-symbol cover: the continuation
of the Eisenstein series, the continuation of the intertwining operators, the functional
equation, and the bounds along root hyperplanes. The proof uses only the first,
`KPCoverSmoothEisensteinMeromorphicContinuation`, and of it the Fréchet form: near every
parameter, one analytic denominator and a numerator with values in a weighted Fréchet space of
functions of uniform moderate growth. This module does not prove the hypothesis.

The model for that conjunct is J. Bernstein and E. Lapid, *On the meromorphic continuation of
Eisenstein series*, J. Amer. Math. Soc. 37 (2024), Theorem 2.3 (1), p. 191, and the Corollary
at the end of §8.6, p. 226, which concern automorphic inducing data on the linear group
\(G(\mathbb A)\). Two features of the hypothesis go beyond that paper: the finite central cover,
and smooth sections that are not finite under the archimedean maximal compact subgroup, which
Bernstein and Lapid leave outside their scope (p. 189).

The constant term is the one of D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), §II.1. Proposition II.1.2, p. 110, computes the integral of the
Eisenstein series over the rational quotient of the lifted upper unipotent subgroup, with the
additive Haar measure of quotient volume one fixed on p. 109. Theorem II.1.3, p. 111, invokes
the principle of the constant term, and p. 112 applies it to locate the singularities of the
normalized Eisenstein series.

## Why a uniform continuation is needed

The hypotheses of `KPContinuedConstantTermMeromorphyStatement` make
\(\nu \mapsto\) `Eis ν f g` meromorphic on \(U\) for each \(g\) separately. This does not
pass through the integral over \(N(K)\backslash N(\mathbb A_K)\): a family such as
\(1/(\nu - z(x))\), meromorphic in \(\nu\) for every \(x\), integrates over \(x\) to a function
with a branch cut along the values of \(z\). What does pass through the integral is a
continuation with one local denominator and with numerators bounded uniformly on compact sets
of the cover. The Fréchet form of the continuation in the hypothesis supplies it.

## The constant term as an integral over a fundamental domain

`borelConstantTerm_eq_borelWhittakerDomainIntegral_one`: let `L` be a continuous lift of
\(N(\mathbb A_K)\) compatible with the block lifts of the family `U` (`IsCompatibleBorelLift`)
and equal to `s` on the rational points, and let \(\mu\) be a covolume-one Haar measure on
\(\mathbb A_K\). For a continuous function \(\varphi\) left invariant under
\(s(\mathrm{GL}_r(K))\), `borelConstantTerm U φ g` equals
`borelWhittakerDomainIntegral L 1 μ φ g`, the integral of \(x \mapsto \varphi(L(x)g)\) over
the fundamental domain `patternAdeleDomain` of \(N(K)\) in \(N(\mathbb A_K)\) (module
`Langlands.Covering.UnitriangularPatternDomain`). That domain is a Borel set
(`measurableSet_patternAdeleDomain`) contained in a compact set
(`patternAdeleDomain_subset_compact`). The proof rewrites by
`borelConstantTerm_eq_patternIntegral` (module
`Langlands.Covering.GenuineBorelAverageComparison`) and evaluates the trivial character.

`isMeromorphicOn_borelConstantTerm_of_locallyUniform`: let `Dom` be open and dense, and let
`Φ ν` be continuous and left invariant under \(s(\mathrm{GL}_r(K))\) for \(\nu\) in `Dom`.
Suppose that

* `Φ` is locally uniformly holomorphic at every point of `Dom`
  (`IsLocallyUniformHolomorphicAt Φ Dom ν₀`), and
* near every point \(\nu_0\) of \(\mathbb C^m\) there is a function \(d\), analytic at
  \(\nu_0\) and not identically zero near \(\nu_0\), with `fun ν g => d ν * Φ ν g` locally
  uniformly holomorphic at \(\nu_0\) relative to `Dom`.

Then \(\nu \mapsto\) `borelConstantTerm U (Φ ν) g` is meromorphic on `Dom` in the sense of
`IsMeromorphicOn`, for every \(g\). The proof uses the characterization `isMeromorphicOn_iff`.
On `Dom` the constant term is the domain integral of the first lemma.
`exists_differentiableOn_borelWhittakerDomainIntegral` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction`, with the trivial
character) makes the domain integral of a locally uniformly holomorphic family holomorphic near
each point. Applied to `Φ` at points of `Dom` it gives differentiability on `Dom`; applied to
`d · Φ` near an arbitrary point it gives a holomorphic numerator on a ball on which \(d\) is
analytic. `borelWhittakerDomainIntegral_const_mul` identifies that numerator with \(d\) times
the constant term on the intersection with `Dom`. This is the argument of the Whittaker
reduction in `KPEisensteinWhittakerUniformReduction` with the character replaced by the trivial
one.

## Uniform bounds from the Fréchet continuation

The private lemmas of this module repeat those of
`Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyProof`, where they are also
private, and the proof uses them as follows.

* Two continuations, one given in the statement and one from the first conjunct
  `KPCoverSmoothEisensteinMeromorphicContinuation` of `KPCoverSmoothSectionsStatement`, agree on the dominant chamber of sufficiently regular
  parameters, which is open and nonempty, so the scalar identity theorem makes them agree on
  their common domain.
* Point evaluation of the Fréchet representative gives, near every \(\nu_0\), an analytic
  denominator \(a\) with nonzero germ at \(\nu_0\) and a holomorphic numerator \(H(\nu, g)\),
  bounded uniformly in \(\nu\) near \(\nu_0\) on every compact set of the cover, continuous and
  left invariant in \(g\), and equal to \(a(\nu)\) `Eis ν f g` on the domain \(U\). The data for
  the weighted growth spaces come from the smoothness of the general linear group scheme and a
  closed positive matrix embedding.
* On \(U\) the quotient by \(a\) is locally uniformly holomorphic, continuous and left invariant
  under the rational lift.

`kpContinuedConstantTermMeromorphy_of_smoothSections` fixes the continuous compatible lift `L`
of \(N(\mathbb A_K)\) given by `exists_continuous_compatibleBorelLift` and applies
`isMeromorphicOn_borelConstantTerm_of_locallyUniform` with `Dom = U` and `Φ ν = Eis ν f`: the
third point gives the regularity and the first hypothesis, and \(d = a\) with the numerator
\(H\) gives the second hypothesis. Openness and density of \(U\) come from the meromorphy of
`Eis ν f 1` on \(U\).
