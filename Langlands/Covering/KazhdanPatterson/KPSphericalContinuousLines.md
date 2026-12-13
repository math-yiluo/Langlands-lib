# Continuous spectral lines and spherical polynomial bounds

`KPSphericalLineComparison x t w₀ c b` describes the discrepancy between a
summable discrete family with coordinates $x_i$ and coefficients $c_i$ and
a distinguished term at $t$ with coefficient $b$. For every finite set $T$
of places and family of real polynomials $R_w$, write
$P(y)=\prod_{w\in T}R_w(y_w)$. The condition asks for one family of lines
with measurable real coordinates $u_{\ell,w}$ in $[0,1]$ and integrable
complex densities $d_\ell$ with summable $L^1$ norms, satisfying

$$
 \sum_i P(x_i)c_i-P(t)b
 =\sum_\ell\int_{\mathbb R}P(u_\ell(s))d_\ell(s)\,ds.
$$

The right side uses `HasSum`, and the left side uses `tsum`. At $w_0$
each coordinate has the form $A+B\cos(\omega s+\delta)$ with $B\omega\ne0$.
The constants may depend on the line. No countability hypothesis is needed
on either index type.

## Estimate and proof

`KPSphericalLineComparison.bound` assumes also $x_{iw}\in[0,1]$ for all
$i,w$. It proves summability of $c'_i=P(x_i)c_i$ and constructs a finite
measure $\mu$ concentrated on $[0,1]$ with every singleton null, such that
for $b'=P(t)b$ and all real polynomials $Q$,

$$
 \left|\sum_i Q(x_{i,w_0})c'_i-Q(t_{w_0})b'\right|
 \le \int |Q(a)|\,d\mu(a).
$$

The product $P$ is continuous and bounded on the compact product of unit
intervals. Its bound controls both the new discrete coefficients and the
$L^1$ norms of $D_\ell(s)=P(u_\ell(s))d_\ell(s)$. To test also by $Q$, insert
$w_0$ with polynomial $Q$ if absent, or replace $R_{w_0}$ by $Q R_{w_0}$.
The resulting comparison has the same lines with densities $D_\ell$.

`countable_cosine_fibre` covers each nonempty fibre by two arithmetic
progressions using the two possibilities for equality of cosines. Thus all
fibres are Lebesgue null. `exists_polynomial_majorant_of_cosine` applies
`exists_polynomial_majorant_of_lines`, which needs only measurable
coordinates in the unit interval with null fibres. The measure is the sum
of the pushforwards under $u_{\ell,w_0}$ of $|D_\ell(s)|\,ds$. Summability
of the norms gives finiteness. Absolute continuity on each line and the
null fibres give zero mass on singletons. Since $|Q|$ is bounded on the
unit interval it is integrable against the sum. Integration against the sum
of measures and the triangle inequality give the claimed bound.

## Origin and scope

This internal model is motivated by Y. Z. Flicker, *Automorphic forms on
covering groups of GL(2)*, §4.2, pp. 167–169, especially Lemmas 1 and 2 on
p. 168 (source `flicker-1980-covering-groups-gl2`, SHA-256
`ae4892286494572ea18a512b802c66f7d83af68c1e3dd603d7283e6e63a35d3b`).
The comparison there singles out one spherical variable and decomposes the
continuous contribution over components with an imaginary twist parameter.
After normalization by a square root of the common determinant, two unitary
parameters on such a line can have the form $e^{\pm i(\omega s+\delta)}$.
Their sum yields a cosine, which can be affinely rescaled. The definition
assumes the coordinate formulas, absolute convergence and comparison for the
polynomial products. The theorem supplies the measure estimate conditional on
these data. Identifying the actual spherical transforms and establishing the
automorphic trace comparison are separate inputs.
