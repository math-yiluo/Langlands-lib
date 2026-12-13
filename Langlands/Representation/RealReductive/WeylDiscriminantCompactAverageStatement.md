# The compact average of the inverse Weyl denominator

`Langlands.RealReductive.WeylDiscriminantCompactAverageStatement` asks
whether for a real reductive group of inner type, Iwasawa coordinates `d`
and Haar measure `μ` on the norm-one group `⁰G`, there exists `C ≥ 0` with

\[
  \int_K |D(xk)|^{-1/2}\,dk \le C\,\Xi(x)
  \qquad \text{for }\mu\text{-almost every }x\in{}^0G.
\]

Here `K = R.maximalCompact` carries Haar probability, `D` is the Weyl
discriminant of `R` and `Ξ` is `RealReductiveGroup.sphericalXi d`.
The reciprocal is taken in the extended nonnegative reals. At a singular
point the integrand is infinite. Thus the bound includes nullity of the
singular set on almost every compact translate. Averaging the estimate
against a nonnegative right `K`-invariant function `f` and using Haar
invariance bounds the integral of `f |D|^{-1/2}` by `C ∫ f Ξ`.

## Counterexample in the real general linear group

The estimate fails even for `glReal 2`. The argument here is a paper
counterexample. The proposition is retained so that conditional results
using this hypothesis have an explicit meaning.

Take \(G=\mathrm{GL}_2(\mathbb R)\) with the transpose involution.
`glRealConnectedRealPoints` and `connectedRealPointsInnerType` give inner
type. By `generalLinearStructure`, the Lie algebra consists of all real
\(2\times2\) matrices, \(K=\mathrm O(2)\) and
\({}^0G=\{g:|\det g|=1\}\). Iwasawa coordinates exist by
`RealReductiveGroup.nonempty_iwasawaCoordinates`. Give the norm-one group
its Borel structure and any Haar measure.

For eigenvalues \(a,b\) of \(g\) over \(\mathbb C\), the eigenvalues of
conjugation on matrices, with multiplicity, are \(1,1,a/b,b/a\).
Indeed, triangularize \(g\) and use the tensor product of its action with
the dual action. Thus the shifted characteristic polynomial has a factor
\(t^2\) for every \(g\). The coefficient of \(t^2\) is nonzero at
\(\operatorname{diag}(2,1)\), in the identity component. This checks the
least-index convention in `RealReductiveGroup.weylDiscriminant`. For a
rotation \(k_\theta\), the full discriminant is therefore

\[
  D(k_\theta)=(1-e^{2i\theta})(1-e^{-2i\theta})=4\sin^2\theta.
\]

The rotation subgroup has index two, so Haar probability restricts to
\(d\theta/(4\pi)\) on one period. Write \(F(x)\) for the left side of the
proposed estimate. Since \(|\sin\theta|\le\theta\) for \(0<\theta<1\),

\[
  F(1)\ \ge\ \frac{1}{8\pi}\int_0^1\frac{d\theta}{\theta}=+\infty.
\]

This also rules out the almost-everywhere bound. The extended reciprocal
is continuous as a function into \([0,+\infty]\), including at zero of the
denominator. Fatou's lemma gives \(F(1)\le\liminf_j F(x_j)\) for any
sequence \(x_j\to1\) in the norm-one group. The spherical function is
continuous and equals one at the identity (`continuous_sphericalXi` and
`sphericalXi_one`). For each finite \(C\ge0\), a neighbourhood of the
identity therefore satisfies \(F(x)>C\Xi(x)\) throughout. Otherwise one
could choose a sequence approaching the identity with the opposite
inequality. Every such neighbourhood has positive Haar measure.

## Comparison with the sources

Harish-Chandra, *Two theorems on semi-simple Lie groups* (1966), §18,
Theorem 4, printed p. 109, includes the factor \(\Delta_M\) multiplying
\(F_f\). On p. 110, immediately above Lemma 35, the determinant defining
\(D_{\mathfrak h}\) on the regular Cartan stratum is taken on
\(\mathfrak g/\mathfrak m\). Here \(\mathfrak m\) is the centralizer of
\(\mathfrak h\cap\mathfrak p\), as specified at the bottom of p. 110.
On the stratum the full discriminant also includes the determinant on
\(\mathfrak m/\mathfrak h\), by multiplicativity for the invariant
filtration. For a compact Cartan, \(\mathfrak m=\mathfrak g\), so the
transverse determinant is one. Accordingly §19, Theorem 5, printed
p. 112, averages the indicator of the compact Cartan stratum.
The same distinction already occurs for rotations in the connected group
\(\mathrm{SL}_2(\mathbb R)\), where removing the scalar line removes a
single factor \(t\) from the shifted polynomial and leaves the same
\(4\sin^2\theta\).

*Discrete series for semisimple Lie groups II* (1966), §18, Lemma 25,
printed p. 35, explicitly takes \(D_{\mathfrak h}\) from Lemma 35 of
*Two theorems*. Summing these stratum estimates cannot insert the
missing factors on \(\mathfrak m/\mathfrak h\). The counterexample concerns
the proposed full discriminant estimate and leaves both source results
intact.

* *Two theorems on semi-simple Lie groups*, source
  `provided-3315156dfd5120bb69df4005d1cb66c074532e8f8ab3cd2459c5990658370e91`, SHA-256
  `aff3875a87ea64bb7acc14aab723ba8fe665b79ad89ef19ecf90e0445a9cce2c`.
* *Discrete series for semisimple Lie groups II*, source
  `harish-chandra-1966-discrete-series-ii`, SHA-256
  `3ad72529bddbfe96e537bc3f49df6aa3223169c2abbe265d858c32c48545f3d9`.
