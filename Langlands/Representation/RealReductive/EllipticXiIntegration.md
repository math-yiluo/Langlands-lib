# A spherical majorant integrated in both variables

For the order-zero bound in Wallach, *Real Reductive Groups I* (1988),
§§7.4.3–5, pp. 244–247, this module derives a weighted integrability result
from compact averaging and the spherical product formula. The kernel is
\[
 |D_G(t)|\,\Xi(g^{-1}tg)(1+\sigma(g))^{-r}
\]
on the elliptic Cartan times the zero group. It is continuous as an extended
nonnegative real function. `exists_ellipticXiKernel_lt_top` gives a natural
number \(r\) for which the iterated integral is finite.

Choose \(r\) above the threshold in `xiSquareWeightIntegrable`. Left Haar
invariance and Tonelli allow replacement of \(g\) by \(kg\) and averaging
over the maximal compact subgroup. The Cartan decomposition shows that
this preserves the length. At fixed \(g\), conjugation averaging on the
compact group now produces a continuous nonnegative class function, to
which `exists_elliptic_integral_le` applies. Its compact integral is unchanged
by the averaging, by Fubini and two-sided invariance. The spherical product
formula evaluates the remaining compact integral with spherical factor
\(\Xi(g^{-1})\Xi(g)=\Xi(g)^2\), using inversion symmetry. The chosen
weighted square is integrable, giving the desired finiteness.
