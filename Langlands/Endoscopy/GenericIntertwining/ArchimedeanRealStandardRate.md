# Testing real GL standard module exponents by tempered decay

Let a real standard module map nontrivially to an irreducible admissible
block embedded in an irreducible unitary tempered Hilbert representation.
This module derives an inequality on the exponents of the standard module
for use with the GL factors in Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, [§§1.7 and 2.5](https://arxiv.org/abs/2410.13504).

For a compact-finite dual principal series vector $z$ and a compact-finite
standard vector $v$, `realStandardCoefficient` is the integral
$$C(z,v;g)=\int_{O(n)}z(kg)v(k)\,dk.$$
Write $a(t)=\operatorname{diag}(\exp(td_i))$. By
[invariance of the pairing](../../Representation/Archimedean/RealReverseTransfer.md),
$C(z,v;a(-t))$ is the integral of $v(ka(t))z(k)$. Pushing Haar measure
to the matrix orthogonal group gives the coefficient in the
[principal series analyticity theorem](../../Representation/Archimedean/PrincipalSeriesMatrixCoefficientAnalytic.md),
whose derivative acts on $v$ by the diagonal Lie algebra element.
The standard map is surjective by irreducibility. If pairing with $z$
annihilates its kernel, [analytic transfer](ArchimedeanGLAnalytic.md)
applies. Hence `realStandardCoefficient_rate` bounds any lower exponential
rate for $C(z,v;a(t))$ by $-\rho(d)$.

Group the inducing list into successive classes of equal block exponent,
with strictly decreasing exponents between classes. Use the zero-based
class index $d_p$ at each position $p$, counting a block of rank two
twice. Write $t_p$ for the corresponding block exponent. Then
`real_tempered_weighted_nonneg` gives

$$\sum_p d_p t_p\ge 0.$$

The argument uses the [lower bound construction for real Langlands
dominance](../../Representation/Archimedean/RealLanglandsDominanceCore.md).
Irreducibility within each class supplies a Levi witness, and the density
theorem gives a dual vector annihilating the kernel with nonzero leading
pairing. The [asymptotic lower bound](../../Representation/Archimedean/RealLanglandsDominanceAsymptotics.md)
on this very coefficient uses the matrices with entries $(m+1)^{d_p}$.
These are $a(\log(m+1))$. The position exponents can be replaced by the
block exponents by `scaleExponent_re_flat`. Their contribution gives the
rate $-\rho(d)-\sum_p d_p t_p$, so the preceding estimate yields the
inequality.
