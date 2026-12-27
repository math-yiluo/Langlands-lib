# Deformation from pointwise tests on flat sections

`Langlands.Endoscopy.CoTempered.OrderedFlatStatement` applies
`OrderedCompactStatement` to the two families used in the comparison of
intertwiners in AGIKMS Proposition B.3.2. This internal criterion allows
two different parabolics, Levi subgroups and spaces of inducing coefficients.

Fix an open subgroup \(K\) of a locally compact nonarchimedean group \(G\).
An `OrderedFlat.Line` for \(X\) consists of a Levi parabolic \(P\), a family
of inducing representations \(\pi_z\) on one space, a `FlatPicture` and
an equivariant isomorphism from \(X\) to \(I_P(\pi_0)\). The picture requires
\(G=PK\) and extension of each section to a flat family, meaning that its
restriction to \(K\) is constant. Write \(D,E\) for such lines for \(X,Y\)
with the same \(K\).

For \(f:X\to Y\), `OnSections D E f` asks for an intertwiner \(T_z\)
between the induced representations at each \(z\in\mathbb C\), agreeing
with \(f\) at zero via the given identifications. For every flat source
family \(s_z\), every \(a\in K\) and every linear form \(\phi\) on the
target inducing space, it requires continuity at zero of
\[
  z\longmapsto\phi((T_z s_z)(a)).
\]

Assume \(Y\) is admissible, \(k:X\to Y\) is an equivariant bijection and
the source inductions are irreducible at nonzero parameters accumulating
at zero. If `OnSections` holds for both \(f\) and \(k\), the compact
criterion implies `OrderedCoefficients.Varies f k`. This gives the
deformation on the original carriers \(X,Y\).
