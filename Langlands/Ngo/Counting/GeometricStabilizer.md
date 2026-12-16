# Stabilizers and torsion-free subgroups

Suppose a locally finite type commutative group scheme \(G\) over a
finite field \(k\) acts on a \(k\)-scheme \(X\). The stabilizer scheme
over \(X\) is the pullback of the action graph \((g,x)\mapsto(gx,x)\)
along the diagonal. `HasQuasiCompactGeometricStabilizers` requires the
projection of its fibre at each \(x\in X(\bar k)\) to
\(\operatorname{Spec}\bar k\) to be quasi-compact.

`GeometricStabilizerStatement` asserts that under this hypothesis,
for each \(x\) the subgroup
\[
  S_x=\{h\in G(\bar k)\mid hx=x\}
\]
has finite image in \(G(\bar k)/G^0(\bar k)\). Every element of \(S_x\)
has finite order. Consequently any torsion-free subgroup of \(G(\bar k)\)
acts freely on \(X(\bar k)\).

This is the consequence of the finite type stabilizer hypothesis used in
the lattice and twist arguments in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§8.1.9–12, pp. 138–140. The projection of the
stabilizer is locally of finite type by `SchemeActionStabilizer`.
A quasi-compact fibre meets only finitely many open components under
the map to \(G_{\bar k}\). Hence every stabilizing element has a
positive power in the neutral group, where geometric points over the
finite field are torsion. The statement allows \(S_x\) itself to be
infinite and concerns freeness on geometric points.
