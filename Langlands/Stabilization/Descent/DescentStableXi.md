# Fixed components under stable conjugacy

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.3.2, pp. 788–789, the auxiliary distribution at a parameter
uses a representative \(\epsilon\) in the stable class with quasi-split
connected centralizer. The formula includes the order of the Galois-fixed
part of \(\Xi_\epsilon=Z_G(\epsilon)/G_\epsilon\). The following derived
statement addresses independence of that factor alone, for arbitrary
stable transporters. It does not require quasi-splitness.

Write \(Z_a\) for the full twisted centralizer of a rational semisimple
point \(a\). Suppose \(b=x^{-1}a\theta(x)\) and
\(x\sigma(x)^{-1}\) belongs to the geometric stable centralizer of \(a\)
for every \(\sigma\in\Gamma_F\). `DescentStableXiStatement` gives a
bijection
\[
  (Z_b(\bar F)/Z_b^\circ(\bar F))^{\Gamma_F}
  \longrightarrow (Z_a(\bar F)/Z_a^\circ(\bar F))^{\Gamma_F}.
\]
It sends the class represented by \(y\) to that of \(xyx^{-1}\), where
`DescentStableXi.into` views a centralizer point in the ambient group.
Conjugation transports the identity components, and the discrepancy
with Galois action is conjugation by a stable centralizer element. This
acts trivially on components since it is a product of an ambient central
point and a point of the identity component.

Given `DescentRationalXiStatement`, two points with the same global
parameter under `Input.Parameters.chi` have equal fixed orders and equal
products
\[
  |\ker(H^1(F,Z_a^\circ)\to H^1(F,Z_a))|\,|Z_a(F)/Z_a^\circ(F)|.
\]
The equality concerns the product. Separate invariance of these two
factors and transport of the unipotent distributions are outside the claim.
