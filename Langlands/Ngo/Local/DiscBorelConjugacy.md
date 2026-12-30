# Conjugacy by an integral point and a Borel point

`Langlands.Ngo.Local.DiscBorelConjugacyStatement` isolates a step in
specializing centralizer directions for the conductor in Ngô §3.7.
The intended field is a separable closure of a Laurent series field
with algebraically closed constants. The result concerns the conjugator
and makes no integrality assertion about the two Lie elements.

Let \(G\) be a split pinned group over a field \(k\) satisfying
`GoodCharacteristic` for the chosen base. Use the action representing
the adjoint action and a characteristic map \(\chi\) for this pinning.
Let \(R\) be a henselian valuation domain over \(k\) with separably closed
residue field and separably closed fraction field \(E\). Use compatible
algebra structures in this tower. Let \(B\) be the dynamic parabolic
for `p.positiveGm`, the positive Borel subgroup.

For \(x,y\in\mathfrak g(E)\) with \(\chi(x)=\chi(y)=c\) and the root
discriminant invertible at \(c\), there exist \(g\in G(R)\) and
\(v\in B(E)\) such that
\[
  \operatorname{Ad}(g_E v)x=y.
\]
The order of the factors allows one to apply the integral change of
coordinates \(g_E^{-1}\) to \(y\) and obtain a Borel translate of \(x\).
This is a derived consequence of smoothness of the regular section orbit
and the valuative criterion for the proper flag quotient.
