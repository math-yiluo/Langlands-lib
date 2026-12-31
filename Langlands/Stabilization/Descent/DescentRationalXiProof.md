# Counting fixed components by the connecting class

`descentRationalXi` proves `DescentRationalXiStatement` for the full
centralizer \(Z\), with \(j:Z^\circ\to Z\). The order in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.3.2,
pp. 788–789, counts Galois-fixed geometric components. The proof computes
this global order using the connecting class for \(j\). Put
\[
 K=\ker\bigl[H^1(F,Z^\circ)\to H^1(F,Z)\bigr],\qquad
 R=Z(F)/j(Z^\circ(F)).
\]
Here \(K\) is the fibre of the neutral class in pointed cohomology.

`Represents Z k x` relates a geometric point \(x\) to a kernel class \(k\)
when some cocycle for \(k\) maps to \(x^{-1}\sigma(x)\). Every kernel class
has such a point by neutrality of its image. Conversely, if the coset of
\(x\) is fixed, `liftClass` lifts these elements through \(j\). Injectivity
of \(j\) gives the cocycle identity and allows local constancy to descend
from the Galois orbit map. The lift maps to a coboundary. Changing the
representative by right multiplication by \(j(b)\) changes the lift by
\(z_\sigma\mapsto b^{-1}z_\sigma\sigma(b)\), so the class depends only on
the coset. Left multiplication by a rational point preserves the cocycle.

For \(x,y\) representing the same class, the cohomology relation gives a
\(b\) for which \(y(xj(b))^{-1}\) is Galois fixed. Affine Galois descent
in `StableIndexCount` gives a rational point translating the coset of
\(x\) to that of \(y\). By injectivity and the same descent argument for
\(Z^\circ\), a rational point of \(Z\) lying geometrically in the image of
\(j\) already comes from \(Z^\circ(F)\). Hence two rational translations
agree on a coset exactly when their rational component classes agree.

`decomposition` chooses a point over each kernel class and a rational
representative of each rational component. For choices \(x_k\) and \(r_c\), the map
\[
 K\times R\longrightarrow \bigl(Z(\bar F)/j(Z^\circ(\bar F))\bigr)^{\Gamma_F},
 \qquad (k,c)\longmapsto [r_c x_k]
\]
is a bijection. Indeed, the class determines \(k\), and within this fibre
`translate_eq` and `Represents.transitive` give uniqueness and existence
of \(c\). Inverting the bijection gives the required equivalence of sets.
The product formula for `Nat.card` gives the order \(|K|\,|R|\).
The kernel contains the class of
the identity and the rational quotient contains its identity coset. The
product thus has order one exactly when both sets are subsingletons, and
for the rational quotient this means surjectivity of \(j\) on rational points.
