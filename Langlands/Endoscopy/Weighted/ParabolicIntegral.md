# Integration of a separated weight in parabolic coordinates

`ParabolicIntegralStatement` gives a twisted version of the integration
step following (6.2) of Arthur, *The local behaviour of weighted orbital
integrals*, pp. 251–252, for a single summand with a separated weight.
The application is to the deformed weights of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–196. The statement uses `ParabolicMeasures` and assumes both
the Iwasawa measure formula and the indicated commutator Jacobian. The
module gives no proof.

Write $i,j$ for the inclusions of the Levi group and its twisted space.
For a continuous character $\omega$, continuous $c:K\to\mathbb C$ and
Schwartz–Bruhat test $f$ on the ambient twisted space, define

$$
g(y)=\int_{U\times K} f(k^{-1}j(y)u k)\,\omega(k)c(k)\,du\,dk.
$$

This is `ParabolicMeasures.compactConstant`. It uses the specified $dk$
with no further normalization. For $c=1$, multiplication by `P.root y`
gives `ParabolicChart.constant`. The first conclusion says that $g$ is
locally constant and compactly supported. Indeed, the closed embedding
of the twisted Levi times $U$ and compactness of $K$ bound the support in
$(y,u)$ by a compact set. On that set local constancy of $f$ gives local
constancy in $y$ uniformly in the integration variables. Neither the
character nor $c$ varies with $y$.

Let $A,H$ be the corresponding stabilizing subgroups for $p,j(p)$, with
their Haar measures identified by the chart. Suppose $\omega$ kills
$H$ and $U$. Let $v$ on the Levi and $w$ on the ambient group be left
invariant under $A$ and $H$ respectively. At $x=i(m)n k$, require
$w(x)=v(m)c(k)$ whenever $f(x^{-1}j(p)x)\ne0$. For the positive
Jacobian $a$ of `P.Jacobian p a`, the second conclusion is

$$
a\int_{H\backslash G} f(x^{-1}j(p)x)\,\omega(x)w(x)\,d\dot x
=\int_{A\backslash M}g(m^{-1}pm)\,\omega(i(m))v(m)\,d\dot m,
$$

with integrability on the right following from integrability on the
left. To see the factor, pull back the left integral to the product
measure scaled by $a$ in `ParabolicComparison`. For each $m$ change
$n$ to the commutator with $j(m^{-1}pm)$. This sends the scaled
unipotent measure to $du$. The factor $v(m)c(k)$ survives the change,
so integration in $(u,k)$ gives exactly the displayed $g$. The formula
leaves discriminant factors outside both integrals.
