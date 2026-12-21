# Comparing the two powers of a twisted Levi point

Waldspurger, *Le lemme fondamental pondéré tordu*, §4.2, pp. 141–142,
defines compactness in a semidirect product over an extension and notes
its dependence on the chosen lift. Section 5.1(1), p. 147, uses
compactness for the matching classes. `LeviCoordinates` gives a criterion
for comparing the ambient coordinates used in an integral with geometric
coordinates used in a diagram. It retains the compatibility condition on
the choices of origin.

A `MultiplicativeChart` sends the two actions on a twisted space to left
and right multiplication via a fixed homomorphism. For two such charts
\((i,z)\) and \((f,y)\), `PowerAgreement` means there are one point \(o\),
one positive integer \(m\), and one group element \(x\) with
\[
  z(o)^m=i(x), \qquad y(o)^m=f(x).
\]
Finite order of both images of the same point suffices, by taking a
product of exponents and \(x=1\).

`PowerAgreement.uniform` keeps \(m\) fixed and allows the point to vary.
Write a point as \(a o\). For each \(n\), the two powers have simultaneous
expressions \(i(g_n)z(o)^n\) and \(f(g_n)y(o)^n\). The induction starts
at \(g_0=1\) and uses \(g_{n+1}=a\,\mathrm{ad}(o)(g_n)\), since the
chart identifies the right action at \(o\) with multiplication on the
right. At \(n=m\) the common element is \(g_m x\).

`diagramCoordinate_chart` verifies the chart laws in the semidirect
product by the automorphism group. On the ambient side, equivariance for
the left action and the conjugation law in `LeviMatching` give the right
action law. Applying the uniform calculation gives `LeviCoordinates.common`.
The ambient homomorphism restricted to the Levi is a closed embedding
because the Levi is the centralizer of a subgroup. No invariance under
arbitrary changes of the geometric lift is asserted.
