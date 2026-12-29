# Central integration of real orbital forms

`OrbitalCentralTransformStatement` gives the pairing on compact tests in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), II.1.10 (3)–(4), pp. 213–214, used for V.2.1 (6), pp. 496–497.

Use a geometrically inner real chart. Write \(N\) for the image of the
real points of the derived group, \(C\) for a subgroup of the real centre,
and \(\chi=\lambda_\natural^{-1}\) in the convention of II.1.10. Assume
\(\chi\) continuous. Use a right invariant Borel measure \(\nu\) on \(C\),
finite on compacts, with the chosen Haar normalization in the application.
`CompactCentralTransport` requires that for every compact \(K\) in the
chart, the set of \(c\in C\) such that \(cN\) meets \(K\) is compact.
This is an explicit geometric hypothesis for the support argument.

Let \(O\) be the span of the raw orbital integrals `realOrbitForm` with
neutral stabilizers, the given source character and orbital measures, and
absolute convergence on compact smooth tests. For \(F\in O\) and a compact
smooth test \(f\), put \(f_c(x)=f(cx)\). Then `centralCoefficient`
\(c\mapsto\chi(c)^{-1}F(f_c)\) is continuous, compactly supported and
integrable. The statement gives a bilinear pairing
\[
 P(F)(f)=\int_C \chi(c)^{-1}F(f_c)\,d\nu(c).
\]
For \(E,F\in O\) with \(E(f)=F(f_z)\) one has \(P(E)=\chi(z)P(F)\).
In MW's dual action \(F^z(f)=F(f_{z^{-1}})\), this gives the factor
\(\lambda_\natural(z)\). There is no additional discriminant or volume factor.

The compact estimate of `RealOrbitalOrderStatement` controls small changes
of the translate on a common compact set. Each orbital generator at \(x\)
sees only \(Nx\), so one applies the transport hypothesis to
\((\operatorname{supp} f)x^{-1}\). The pairing is on raw compact tests.
The statement leaves open the identification of its kernel and the passage
to tests compactly supported modulo the auxiliary torus.
