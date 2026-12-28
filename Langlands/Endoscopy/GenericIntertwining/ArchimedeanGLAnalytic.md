# Analytic transfer along diagonal subgroups of GL

Let $a(t)=\operatorname{diag}(\exp(td_i))$ in $\mathrm{GL}_n(F)$.
This module combines the [compact-finite pairing](ArchimedeanGLPairing.md)
with [coefficient decay](ArchimedeanGLRay.md) to test exponents in a
quotient presentation of a Hilbert GL block. The motivation is the GL
parameter of a tempered Levi factor in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, [§§1.7 and 2.5](https://arxiv.org/abs/2410.13504).

`IsAnalyticCoefficientFamily D f` requires that every $f_v$ be real
analytic on $\mathbb R$ with $f_v'(t)=f_{Dv}(t)$. Two such families
agree if they agree at zero for every index. Indeed, all derivatives
of their difference at zero vanish by induction. The identity theorem
used here is `MatrixCoefficientAnalytic.eq_zero_of_iteratedDeriv_eq_zero`
from the [principal series analysis](../../Representation/Archimedean/PrincipalSeriesMatrixCoefficientAnalytic.md).

Let $T$ embed a block $b$ into an irreducible unitary Hilbert
representation $\pi$. In `BlockEmbedding.analytic_family` the index $v$
is a compact-finite vector in $b$, the function is
$\langle x,\pi(a(t))Tv\rangle$, and $D$ is the action of the real
diagonal matrix with entries $d_i$. The proof uses the
[analyticity theorem for Harish-Chandra vectors](../../Representation/RealReductive/AnalyticMatrixCoefficientProof.md).
The infinitesimal character gives finiteness under the center of the
enveloping algebra. The [comparison of derivatives](ArchimedeanGLHarishChandra.md)
and the Lie compatibility of $T$ give the stated differential equation.

Now let $p$ be a surjective compact intertwiner onto the compact-finite
block, with $pD$ equal to the diagonal Lie action after $p$. Suppose the
block is admissible and $f_v(0)=l(v)$ for a compact-finite functional
$l$ killing $\ker p$. `BlockEmbedding.exists_eq_hilbert` obtains a single
$x$ in the block representing $l$ on the quotient and applies uniqueness
to give

$$f_v(t)=\langle Tx,\pi(a(t))T(pv)\rangle.$$

If $\pi$ is tempered, `BlockEmbedding.tempered_quotient_rate` bounds any
exponential lower rate for $t\mapsto f_v(-t)$ by minus the lower triangular
half-sum evaluated at $d$. The sign accounts for the inverse action,
since $a(-t)=a(t)^{-1}$.
