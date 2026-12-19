# The two projected toral arguments

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3
(p. 151) constructs a rational comparison on cocharacters by **inverting**
a map from a barred torus times a connected center. In §6.3 (pp. 170–173)
the two Lie arguments are projected off the respective ambient centers
before applying §3.7. The first group here is \(L=L^\epsilon\), the
second is \(H=\bar L_{\rm sc}[\bar s']\), and \(G\) accounts for the
extra center of \(\bar G\). The two covers have based data \(A,B\).

`CoverProjection` uses `CentralProjection.centralPull`, the restriction
of characters to the connected center and the simply connected torus.
The equation `splits` writes each value of the original toral vector as
the sum of the two restricted evaluations. The derived component in
cover coordinates is `point`. In the application, `x.point` is the
projection of \(Y\), and `y.point` is the projection of \(\bar Y\).
This distinguishes the arguments as in the first equality on p. 173.

`ProjectionSquare` describes the character pullback \(\varphi\) for
the original map, in the direction from characters of \(L\) to
characters of \(H\) and of the extra center. A character killing the
first center pulls back to one killing both barred centers. On the
cover tori the square reads
\[
 \psi^*(\operatorname{res}_B((\varphi\chi)_1))
     = \operatorname{res}_A(\chi)
\]
over the rationals, where \(\psi^*\) is `ψ.pull`. The direction of
this equation uses the inversion in §5.3.

`ProjectedToralPairStatement` is a derived character calculation.
Given this square, a common nonzero integer clearing the cokernel
of the first central pullback, and the §5.3 equation on the original
vectors including the extra central component, the two projected
points correspond under `toralTransport`. The denominator permits a
multiple of each first cover character to be lifted with zero central
restriction. The statement is over a field of characteristic zero.
It does not establish the square for a particular diagram, positivity
of the components, or the stable integral comparisons of §5.7.
