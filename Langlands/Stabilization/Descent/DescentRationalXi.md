# Rational points and the fixed component index

The normalization in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.3.2, p. 789 and the calculation in
VII.5.8, pp. 828–830 involve the order of the Galois-fixed geometric
component group. `DescentRationalXiStatement` gives a derived
arithmetic description of this index. It does not choose between the
two powers of the index in those passages.

For a point `a` of a global input over the number field \(F\), let
\(Z\) be its full twisted centralizer and \(j:Z^\circ\to Z\) the
inclusion of its identity component. Write
\[
 K=\ker[H^1(F,Z^\circ)\to H^1(F,Z)],\qquad
 R=Z(F)/j(Z^\circ(F)).
\]
`Obstructions` is the fibre above the neutral class in continuous
nonabelian cohomology, using locally constant cocycles on the absolute
Galois group with values in geometric points. `Rational` is the
quotient of groups of rational sections.

The statement asserts the existence of a bijection
\[
 \bigl(Z(\bar F)/j(Z^\circ(\bar F))\bigr)^{\Gamma_F}
       \simeq K\times R .
\]
The connecting class of a fixed coset represented by \(x\) is given by
lifting \(x^{-1}\sigma(x)\) through \(j\). Choosing a representative
above each such class accounts for the lack of a canonical product
structure. The statement also gives the product of the two `Nat.card`
values for the index. The index equals one precisely when \(K\) is a
subsingleton and \(Z^\circ(F)\to Z(F)\) is surjective. No finiteness
hypothesis is needed for this criterion, since both factors have
distinguished elements and `Nat.card` of an infinite type is zero.
