# Character support for elliptic SL₂ transfer with prescribed central sign

## Statement

Use the normalizations of `CentralImage`, ultimately from Kaletha,
*Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37
(pp. 74–75). Fix a sign \(\varepsilon^2=1\), a group test \(f_0\) of that
central sign, a Haar measure on the group, and an arbitrary family of elliptic
tori with Borel Haar measures and individual pinning and additive character
parameters. As in `TraceCharacterImage`, the coefficient at a continuous
torus character is \(c_i(\theta)=\int g_i(z)\theta(z)\,dt_i(z)\).

`exists_realTransfers_central_coefficients_iff` and
`exists_padicTransfers_central_coefficients_iff` characterize those families
of coefficients realized by the transfers of one group test with central sign
\(\varepsilon\) and the same elliptic and split regular stable integrals as
\(f_0\). The conditions are as follows.

* In the real case all polynomially weighted absolute sums over the integral
  weights are finite at each index. In the p-adic case each support is finite.
* Under a change of quadratic generator, the corresponding coefficients agree
  after division by \(\kappa_i(t_i)L_i\) as in `GeneratorCompatible`.
* `CentralSupport` holds at every index. Explicitly,
  \(c_i(\theta)\ne 0\) implies \(\theta(-1)=\kappa_i(-1)\varepsilon\).

The two `central_characterIntegrals_iff` theorems give the same criterion
for `HasCharacterIntegrals` of the genuine and auxiliary transfers.

## Proof

The support criterion follows from a compact commutative group argument.
For \(a^2=1\), left invariance of Haar measure gives

\[
 \int g(az)\theta(z)\,dt(z)=\theta(a)\int g(z)\theta(z)\,dt(z).
\]

If \(g(az)=\alpha g(z)\), cancel each nonzero coefficient to obtain
\(\theta(a)=\alpha\) on the support. Conversely, this restriction makes all
character integrals of the translate and of \(\alpha g\) equal. For continuous
\(g\) and characters separating points, `eq_of_characterIntegral_eq` proves
equality everywhere. Apply this with \(a=-1\) in the norm-one torus.

By `TraceCharacterImage` the first two conditions produce a test with the
prescribed coefficients. The last gives the required central law on its
torus transfers. Their trace compatibility allows `CentralImage` to realize
the same torus functions with the required group sign and stable integrals.
In the other direction apply those two image theorems to the given test and
use the support criterion. The comparison of character integrals for the two
other presentations reduces their statements to these ordinary coefficients.
