# The fundamental lemma for unramified cyclic automorphic induction

`cyclicInductionFundamentalLemma` proves
`CyclicInductionFundamentalLemmaStatement` with independent universes for
the two fields. Let \(E/F\) be unramified cyclic of degree \(r\), with
inducing rank \(m\) and ambient rank \(N=rm<p\). For every spherical
test \(\varphi\) and homomorphism \(b\) satisfying the prescribed Satake
condition, \(\varphi\) and \(b\varphi\) have matching orbital integrals.
The base field integral carries the weight \(\kappa(\det g)\), where
\(\ker\kappa\) is the norm subgroup. Each standard maximal compact has
volume one.

The proof applies `cyclicInductionTraceReduction` to
`cyclicInductionSphericalSlopeTrace`. This is the local argument of
Waldspurger (1991), VIII.4–VIII.5, printed p. 894, with the normalization
of Henniart–Herb (1995), §7.8, printed pp. 169–170.

## Reduction to a field

`cyclicInductionMultiplicationReduction` uses induction on the inducing
rank. In the nonelliptic case a proper two-block Levi subgroup gives two
smaller matching problems, both still in tame rank. In the regular
elliptic case one can realize the inducing element \(\gamma\) as
multiplication by a generator of a field \(K/F\) containing a copy of
\(E\). Conjugation and transport to that copy allow an integral basis
of \(K/E\). The reduction transports the spherical tests and Haar
measures along these identifications.

## Comparison at a fixed slope

Write \(m=es\) and \(\operatorname{ord}_E(\det\gamma)=ds\) with \(s\)
the positive gcd of the rank and the determinant order. Thus \(e>0\)
and \(\gcd(e,d)=1\), including when the order is zero or negative.
The norm multiplies the determinant order by \(r\), so the ambient
element has the same slope \(d/e\).

For the given compatible centralizer and quotient measures,
`cyclicInductionGermExistence` supplies compact germ expansions on both
sides. The spherical tests are Iwahori bi-invariant. Evaluating the
expansions on them gives sums of products \(g_F(\beta)t_F(\beta)\)
and \(g_E(\beta)t_E(\beta)\) indexed by partitions \(\beta\) of \(s\).
The trivial character on the inducing side gives the ordinary integral.

By `cyclicInductionGerms` (VIII.1) the coefficients satisfy
\(\Delta(\gamma)g_F(\beta)=g_E(\beta)\), with `inductionTransferFactor`
formed from the specified basis, character, generator and eigenunit.
The traces use the intertwiners of the two expansions, each normalized
by its signed rotation pairings. `cyclicInductionSphericalSlopeTrace`
(VIII.3) applies to these choices and gives \(t_F(\beta)=t_E(\beta)\)
for every partition. Consequently
\[
  \Delta(\gamma)\sum_{\beta} g_F(\beta)t_F(\beta)
  =\sum_{\beta} g_E(\beta)t_E(\beta).
\]
This proves the elliptic identity and hence the asserted matching.
