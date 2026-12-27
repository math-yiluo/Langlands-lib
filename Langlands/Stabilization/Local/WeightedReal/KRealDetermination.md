# Determination on the equisingular space of a real K-Levi

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.11, pp. 489–490, reduce the comparison for a fixed
ambient test to regular orbital integrals. `KRealDeterminationStatement`
gives the implication from the local representation properties in
equations (1)–(4) of that argument. It works separately over each
equisingular rational semisimple class. A representative valid over
a stable class also works over each of its rational classes, since
the conditions on support and on the vanishing parameter restrict
to the smaller set.

Fix a real K-space \(K\), a K-Levi \(L\), covers of its supported
components and an induced space \(R\) on these covers. Let \(C\) give
the orbital data on the induced space. Take the ambient twists to
have finite geometric outer order on the supported components. In
component \(i\), `kCommonRegular R` selects strongly regular Levi
points \(p\) for which
\[
   m_i(p)z_i
\]
is strongly regular in the ambient component. Here \(m_i\) is the Levi
inclusion and \(z_i\) the chosen rational origin of the twisted Levi
chart. The first assertion places the span of these regular orbital
evaluations inside `kEquiGeom R C`, the sum of geometric spaces over
equisingular rational orbits.

Write \(D\) for this sum tensored with the dual common measure line.
For a linear form \(F\) on \(D\), `kEquiLocal R C F` requires a measured
Levi test \(f_s\) for each equisingular rational class \(O_s\) such that

* on the summand over \(O_s\), \(F(d)=I^{K\tilde M}(d,f_s)\), with
  \(I^{K\tilde M}\) the measured geometric pairing `kLocalPairing`,
* for the common regular indices \(p\) and their evaluation distributions
  \(\delta_p\),
  \[
     F(\delta_p\otimes c)=E(f_s)(p)+v_s(p),
     \qquad v_s\in\mathrm{kRegularNull}(C,O_s).
  \]

Here \(c\) is the dual coordinate `coord C` and \(E\) is `kRegularValues C`.
In this frame the regular evaluations include the discriminant square
root and the index for passage from the full to the neutral centralizer.
The error family vanishes wherever the smooth invariant parameter of
`kRegularNull` is less than one. Thus the second condition tests only
nearby common regular values. The geometric pairing contracts the dual
measure with the test measure.

For finite-dimensional chart models the remaining assertions take
`Langlands.Endoscopy.GeometricTransfer.RealLeviRegularDetectionStatement`
as an explicit premise. This is the unweighted real Levi detection
result of the Endoscopy programme. The kernel of the common regular
evaluations on measured Levi tests is zero. Two forms satisfying
`kEquiLocal` agree on \(D\) if they agree on the common regular span
with every dual measure factor.

This is the determination step of V.1.11. In the weighted application
one must separately establish the local representation properties of
V.1.3, p. 475, and V.1.9, pp. 486–489, for the two integrals. The
statement neither defines those integrals nor asserts their equality.
