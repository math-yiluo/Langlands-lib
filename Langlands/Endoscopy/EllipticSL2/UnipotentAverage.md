# Recovering the group integral from lower unipotent integrals

Let $G=\mathrm{SL}_2(F)$ over a normed field with additive Haar measure
$ds$. Write $n(s)$ for `lowerUnipotent s`, the lower unitriangular matrix
with lower-left entry $s$. Suppose $dx$ is right invariant and finite on
compact sets and $r:G\to F$ is continuous with $r(xn(s))=r(x)+s$.
For continuous compactly supported functions $H:G\to\mathbb C$ and
$\psi:F\to\mathbb R$, `lowerUnipotent_average` proves
$$
 \left(\int_F\psi(s)\,ds\right)\int_G H(x)\,dx
 = \int_G\psi(-r(x))\left(\int_F H(xn(s))\,ds\right)dx.
$$

The proof inserts $\psi(s-r(x))$ in the left integral by translation
in $F$. The resulting function of $(x,s)$ has compact support, as seen
by mapping the product of the two supports by $(x,t)\mapsto(x,t+r(x))$.
Fubini and right invariance allow the substitution $x\mapsto xn(s)$
for each $s$. The transformed integrand also has compact support by the
continuous inverse coordinate change $(x,s)\mapsto(xn(s)^{-1},s)$.
Another application of Fubini yields the formula.

Over a proper normed field `integral_eq_of_lowerUnipotent_average_eq`
chooses a nonnegative cutoff of positive integral. Equality of the inner
integrals for all $x$ then implies equality of group integrals. This is
an auxiliary integration argument for the orbital difference in Kaletha,
*Lectures on the Stable Trace Formula with Emphasis on SL₂*, pp. 58–59,
(2.5.1). Its application to elliptic orbits requires a choice of $r$.
