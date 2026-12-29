# Changing the acting group of orbital rows

`Langlands.Endoscopy.Tempered.RowTransportStatement` is a change of coordinates for the character comparison in AGIKMS, Appendix D.4, pp. 188–189. It allows the group of rational points in [the orbital matching equations](OrbitMatchingStatement.md) to be identified with the identity component used for packet tests. The space of Lie algebra tests stays fixed.

Let \(G,H\) be topological groups with Borel measures \(\mu,\nu\), acting on the same topological space \(Y\). Suppose a topological group isomorphism \(b:G\to H\) satisfies \(b_*\mu=\nu\) and \(b(g)x=gx\) for every \(g,x\). For any family \(A\) of measured orbital rows for \(G\), there is a family \(B\) for \(H\) indexed by the same set with the following properties.

* The rows have equal distributions and equal weighted sums `sumOn` for every complex function on \(Y\). The latter equality uses the convention for total Bochner integrals and makes no assertion of integrability for arbitrary functions.
* For any nonarchimedean local field \(F\) making \(Y\) a module with its module topology, each [regular slice condition](RegularRayStatement.md) on \(A\) carries over to \(B\) for the same character germ, unit and weights.
* Take any target rows on an \(F\)-module \(Z\) for a third group \(K\), a chart into \(K\), two discriminant exponents and a relation \(M\) on \(H\)- and \(K\)-tests. Suppose charts \(e,e'\) from \(Y\) into \(G,H\) have equal source and \(e'=b\circ e\) there. If `OrbitalNeighborhoods` holds for \(A,e\) with matching relation \((\varphi,\psi)\mapsto M(\varphi\circ b^{-1},\psi)\), then it holds for \(B,e'\) with relation \(M\).

The last assertion transports a sufficient criterion for matching on small tests. It requires no agreement of the charts outside their common source.
