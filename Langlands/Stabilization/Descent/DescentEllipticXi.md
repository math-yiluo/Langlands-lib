# The global component orders in the two conventions

The fixed geometric component order in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.3.2,
p. 789 and VII.5.8, pp. 828–830 is a global index. This derived
comparison identifies it in the convention of `TwistedElliptic.Components`
from `QuasiTamagawa`. It applies to the full twisted centralizer \(Z\)
of any rational semisimple point of the global input, over its number
field \(F\).

`DescentEllipticXiStatement` first asserts finiteness of `Input.FixedXi`
without requiring an `Input.CentralizerModel`. Inversion converts a coset
\(g Z^\circ(\bar F)\) to \(Z^\circ(\bar F)g^{-1}\). Restricted to
Galois-fixed components this gives a bijection to `Components.Fixed Z F`.
On rational points the statement also converts sections to coefficient
points before inversion, giving a bijection from `DescentRationalXi.Rational`
to `Components.Image Z F`. Under these bijections `Components.toFixed`
records exactly the geometric coset of a rational point. The assertion
specifies the values of both bijections on representatives.

For the second part assume `DescentRationalXiStatement`. Put
\((r,m)=\texttt{Components.orders}\ Z\ F\) and let \(K\) be the fibre above
the neutral class of \(H^1(F,Z^\circ)\to H^1(F,Z)\). The statement gives
finiteness of \(K\) and the formulas
\[
 m=|\texttt{Input.FixedXi}|=|K|r, \qquad r/m=|K|^{-1} \quad\text{in }\mathbb Q.
\]
The inclusion of rational components into fixed components is surjective
exactly when \(K\) is a subsingleton. The order in global descent is one
exactly when the rational order is one and this inclusion is surjective.
These are comparisons over \(F\). The ratio here is distinct in definition
from the product of local factors in the quasi-Tamagawa measure.
