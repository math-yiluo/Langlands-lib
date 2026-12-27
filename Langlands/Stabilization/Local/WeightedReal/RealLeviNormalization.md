# The two normalizations on a real Levi component

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), I.2.4, pp. 34–35, use the orbital integral relative to
the neutral centralizer. V.1.3, pp. 474–475, takes geometric distributions
over equisingular semisimple classes. In V.1.10–1.12, pp. 489–491, these
spaces occur on the components of a real \(K\)-Levi space. This module
states a comparison needed to interpret the continuous distributions
on a single component in both conventions.

Fix a real Levi space \(L\) and the analytic data \(C\) of
`KOrbital.Component` on its group chart. Assume that the chart is
finite dimensional. The Endoscopy statement
`Transfer.Archimedean.OrbitalStatement` supplies convergence for the
raw regular orbital forms. Use the Haar coordinates in \(C\).

Write \(A\) for `realArchOrbital`, constructed using the full rational
centralizer and the topology from charts. Write \(B\) for `C.orbital`,
constructed using the neutral centralizer and the topology from Lie
derivatives. `RealLeviNormalizationStatement` gives a continuous linear
equivalence \(e:A.Q\to B.Q\) of the invariant quotients induced by the
identity on smooth compact tests. At every strongly regular Levi point
\(p\) and every \(y\in A.Q\) it gives
\[
 B_p(e y)=\sqrt{D_p}\,[Z_p:H_p]\,A_p(y).
\]
Here \(D_p\) is the absolute moving discriminant, \(Z_p\) is the full
rational stabilizer and \(H_p\) consists of the rational points of its
algebraic identity component. The factor is `realNormalization C.D C.M p`.
The index uses counting measure on the components.

The pullback \(d\varepsilon=\varepsilon\circ e\) is a linear equivalence
of continuous duals. For each \(s\) it identifies `C.geomOver` of the
rational orbit of \(s\) with `realGeomAt` of \(s\). Thus it maps the sum
over the equisingular classes onto `realEquisingularGeom`. For a component
of an induced \(K\)-Levi the sum on the \(B\) side is exactly the one in
`kEquiPart`. For every subset of strongly regular Levi indices it also
maps the span of their continuous evaluations onto `realRegularSpan` of
the same subset. This includes the indices that are strongly regular in
the ambient group.

The comparison is derived from the normalization of the orbital forms
and the equality of the underlying test topologies. It does not require
an endoscopic identity.
