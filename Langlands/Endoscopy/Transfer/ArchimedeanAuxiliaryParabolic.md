# Constant terms for smooth auxiliary tests

`AuxiliaryParabolicStatement` specializes the smooth parabolic comparison
to the auxiliary test spaces and full stabilizer measures of
[Archimedean](Archimedean.md). It uses `OrbitalStatement` for integrability
and `ParabolicStatement` for the normalized orbit calculation.

Let \(E:J\to H\) and \(B:N\to M\) denote the two auxiliary projections
on rational points, with the twists and affine finite type hypotheses in
the statement. Equip \(J,N\) with the indicated real Lie structures.
`AuxiliaryParabolic` gives a [parabolic chart](ArchimedeanParabolic.md)
from \(N\) to \(J\) with maps \(i,j\). It identifies the two central
tori compatibly with \(i\). There is a map \(d:M\to H\) satisfying
\(E(j(y))=d(B(y))\), and the downstairs product
\((m,u)\mapsto d(m)\cdot E(u)\) is a closed embedding. The dot here
is the right action in the twisted space, so the formula in group
coordinates is \(d(m)\theta(E(u))\).

For compatible central characters, smooth root \(r\) and smooth
coordinate map \((y,g,h)\mapsto h^{-1}j(y)g h\) in twisted notation,
there exists a complex linear map on auxiliary tests given by
\[
 A(f)(y)=r(y)\int_{U\times K} f(k^{-1}j(y)u k)\,du\,dk .
\]
Both integrating subgroups belong to \(J\), in accordance with the
upstairs quotient measures in `stableOrbitalIntegral`. The conclusion
includes smoothness, the inverse character under central translation
and compact support after projection by \(B\). A compact bound for
the support after projection by \(E\) suffices for the input. Indeed
one can undo conjugation downstairs and use the closed product
embedding to bound both \(B(y)\) and \(u\). The central multiplier
passes through the integral because the central element acts trivially
by conjugation on \(U\), so the root is unchanged.

## Stable comparison

Assume the Iwasawa measure formula upstairs. For regular points \(p,q\)
related by \(j(p)=q\), `Common` asks for a bijection from the chosen
stable transversal at \(p\) to the one at \(q\). For each matched pair
of representatives `OrbitComparison` requires equality via \(j\), a
measure-preserving identification of the full stabilizers via \(i\),
the commutator Jacobian condition of `ParabolicChart`, and
\[
 d_J(q)=d_N(p)\,r(x)\,a_x
\]
for the Levi representative \(x\). Here \(d_J,d_N\) are `targetRoot`
from [ArchimedeanMatching](ArchimedeanMatching.md), evaluated at the
row points, and \(a_x\) is the positive commutator Jacobian.
Summing the single-orbit formula gives
\[
 d_N(p)\,SO_p(A(f))=d_J(q)\,SO_q(f).
\]
This is an internal comparison for the supplied charts, measures and
transversals. The hypotheses include the geometric identification of
the classes and the relation between discriminants and Jacobians.
