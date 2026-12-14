# Spherical Hecke characters on rank-two spectral lines

`KPRankTwoSatakeLines` models the comparison with spherical variables in
Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, §4.2,
pp. 167–169, especially Lemmas 1 and 2 on p. 168 (source
`flicker-1980-covering-groups-gl2`, SHA-256
`ae4892286494572ea18a512b802c66f7d83af68c1e3dd603d7283e6e63a35d3b`).
The comparison there uses discrete Satake parameters of prescribed product
and continuous terms varying by an imaginary twist. The formulation here
uses the local spherical Hecke algebras of a family of $p$-adic fields
$F_w$. It allows a separate phase offset on each line at each place.

## Comparison hypothesis

Fix discrete parameters $s_{iw}$ and a distinguished parameter $t_w$, with
complex coefficients $c_i$ and $b$. There are Satake characters $\chi_{iw}$
and $\tau_w$ for those parameters. There are also lines $\ell$ with
integrable complex densities $d_\ell$ whose $L^1$ norms are summable. The
character $\xi_{\ell,r,w}$ on a line has parameters

$$
 \delta_w e^{\pm i(\omega_{\ell w}r+\alpha_{\ell w})},\qquad r\in\mathbb R.
$$

The frequency on each line at the distinguished place $w_0$ is nonzero.
For every finite set $T$ of places and family of spherical Hecke tests
$f_w$, the following equality holds with both sums converging in the
`HasSum` sense and each integrand integrable.

$$
 \sum_i\left(\prod_{w\in T}\chi_{iw}(f_w)\right)c_i
 -\left(\prod_{w\in T}\tau_w(f_w)\right)b
 =\sum_\ell\int_{\mathbb R}
   \left(\prod_{w\in T}\xi_{\ell,r,w}(f_w)\right)d_\ell(r)\,dr.
$$

## Reduction to polynomials

`KPRankTwoSatakeLines.toLineComparison` assumes in addition that each
$\delta_w$ has modulus one and the parameters $s_{iw},t_w$ have unitarizable
spherical realizations with top standard Hecke scalar $\delta_w^2$.
It proves [KPSphericalLineComparison](KPSphericalContinuousLines.md) using
[kpRankTwoSatakeCoordinate](KPRankTwoSatakeCoordinate.md).

The empty product gives summability of $c$. For real polynomials $R_w$,
take the tests `kpRankTwoSatakePolynomial` at each place. The discrete
characters evaluate $R_w$ on the normalized first scalar by
`kpRankTwoSatakePolynomial_eval`. On the lines,
`kpRankTwoSatakePolynomial_cos` evaluates the same polynomial at

$$
 \tfrac12 + A_w\cos(\omega_{\ell w}r+\alpha_{\ell w}),
 \qquad A_w=\texttt{kpRankTwoSatakeAmplitude}(F_w).
$$

These coordinates are measurable and lie in the unit interval because
$0<A_w\le 1/2$. At $w_0$ both amplitude and frequency are nonzero.
Substitution in the integral sum and identification of the discrete sum
with its `tsum` give the polynomial comparison with the original densities.
The theorem assumes the Hecke trace identities and makes no assertion
about existence of the global spectral data.
