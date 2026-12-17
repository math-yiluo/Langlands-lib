# Geometric stabilizers and the component quotient

`Langlands.Ngo.Counting.geometricStabilizer` proves
[`GeometricStabilizerStatement`](GeometricStabilizer.md). Fix a geometric
point \(x\) and write \(S_x\) for the fibre of the stabilizer scheme at
\(x\). Its projection to \(\operatorname{Spec}\bar k\) is quasi-compact by
hypothesis, so the underlying space of \(S_x\) is compact.

The map \(i:S_x\to G_{\bar k}\) pairs the projection to \(G\) through
`stabGroup` with the structure map to \(\operatorname{Spec}\bar k\).
The group \(G_{\bar k}\) is locally Noetherian by local finite type.
Its connected components are open by
`locallyNoetherianConnectedComponentOpen_proof`, so their quotient
space is discrete. The continuous map from \(S_x\) to that space has
compact and hence finite image (`finite_component_range`).

If \(gx=x\), then `stabLift` gives a point of the stabilizer scheme
projecting to \(x\) and \(g\). Pairing it with the identity of
\(\operatorname{Spec}\bar k\) gives a section of \(S_x\). Its composite
with \(i\) agrees with the section corresponding to \(g\) under
`baseChangeCoeffEquiv`, as checked on both pullback projections.
Thus `finite_stabilizer_components` places every `geometricPointComponent`
of a stabilizing element in the finite image above.

By the [comparison of components](../../GroupScheme/FiniteFieldTorsorPoint/PointComponentsProof.md),
the equivalence from \(G(\bar k)/G^0(\bar k)\) to the geometric components
sends the class \(c(g)\) to this very component. Its injectivity gives
finiteness of the image of the stabilizer under \(c\).

All powers of a stabilizing element \(g\) still fix \(x\). Hence the
powers of \(c(g)\) form a finite set and some positive power of \(g\)
lies in \(\ker c\). The [neutral point theorem](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md)
gives finite order for that power over the finite field, and therefore
for \(g\) itself (`stabilizer_torsion`). Finite order is reflected by
subgroup inclusion, so in a torsion-free subgroup the only element
fixing \(x\) is the identity. This argument allows the stabilizer itself
to be infinite.
