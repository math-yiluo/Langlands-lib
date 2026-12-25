# From the two elliptic estimates to continuity on all compact tests

`paleyWienerLift` proves `PaleyWienerLiftStatement`, the analytic
implication from Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1 (2016), V.1.2, pp. 470, 472–473. Its hypotheses
are `ImaginaryAxisBoundStatement`, the one-function propagation result
from the Paley–Wiener estimates of IV.1.3, and the two elliptic estimates
`EllipticEstimates` on each space `testsOn V K` of tests vanishing off a
compact set \(K\). The proof uses only the standard axioms.

The route is that of the source. On p. 472 the estimates (1) and (2)
together with Lemma IV.1.3 show that the family attached to a test with
support in a fixed compact set lies in the Paley–Wiener space and depends
continuously on the test. On p. 473 continuity on all of \(C_c^\infty\)
follows from the definition of its topology and continuity on each fixed
support space. Because the family \(F\) is already given on all tests, no
gluing over increasing compact sets is needed.

## Propagation of the bounds

Fix a radius \(r\) for which `EllipticEstimates P r` holds on a space \(U\)
of tests. For a degree \(N\), `EllipticEstimates.full_bound` takes the
continuous seminorm \(q\) that (2) provides at degree \(N+1\). For each
test \(f\) and index \(e\) the slice \(F(f)_e\) is entire and satisfies
the individual estimate (1) at degree \(N+1\). So
`ImaginaryAxisBoundStatement`, applied with the constant \(q(f)\), gives
\[
(1+d_e+\|w\|)^{N+1} e^{-r\|\Re w\|}\,|F(f)_e(w)| \le q(f)
\]
for all \(w\), with the same radius \(r\). Since
\(1+d_e+\|w\|\ge 1\), dropping one power yields
`weight r (P.size e) N w * ‖F f e w‖ ≤ q f` for every \(f\), \(e\) and \(w\).
Shifting the degree by one also covers \(N=0\), where (1) and (2) are
assumed only for positive degrees. `EllipticEstimates.mem_stage` concludes
that \(F(f)\) lies in `P.stage r`: the slices are entire and the value
\(q(f)\) bounds the weighted supremum in each degree.

## Continuity at a fixed radius

`EllipticEstimates.lift_stage` restricts the codomain of \(F\) to
`P.stage r` and gives a linear map \(T\) into `P.Stage r`, whose topology
is defined by the weighted supremum seminorms `P.seminorms r Set.univ`.
By `Data.seminorm_le`, the bound above shows that the seminorm \(q\) from
degree \(N+1\) dominates the pullback along \(T\) of the degree-\(N\)
supremum seminorm. A seminorm dominated by a continuous seminorm is
continuous, so every pulled-back seminorm is continuous, and
`WithSeminorms.continuous_of_continuous_comp` gives continuity of \(T\).
By construction \(T\) followed by `P.readStage r` is \(F\).

## From compact supports to all tests

`continuous_of_continuous_testsOn` proves the criterion: a complex linear
map \(L\) from the manifold tests to a locally convex real topological
vector space is continuous if its restriction to each `testsOn V K` is.
The topology `testTopology V X` is the infimum of the vector topologies
that are locally convex and make extension by zero from every chart
continuous. So it suffices to show that the topology induced by \(L\) is
one of them. The group, scalar and local convexity conditions are
inherited by induced topologies. For the charts, fix a point \(p\) with
extended chart \(e\). Continuity of \(L\) after extension by zero from the
chart target follows from continuity on the tests supported in each
compact subset \(K\) of the target, by the universal property of the
test functions on an open subset of \(V\). Extension by zero maps these
tests continuously into `testsOn V S`, where \(S\) is the image of \(K\)
under the inverse chart. The set \(S\) is compact because the inverse
chart is continuous on the target. An extended test vanishes off \(S\):
for \(x\) in the chart source, \(e(x)\in K\) would give
\(x=e^{-1}(e(x))\in S\), so the test on the chart target vanishes at
\(e(x)\); outside the source the extension is zero by definition.
Composing with the assumed continuity on `testsOn V S` gives the claim.

For the global lift, `paleyWienerLift` notes that each test \(f\) lies in
`testsOn V K` for its compact topological support \(K\). The radius that
works for this \(K\) puts \(F(f)\) in `P.stage r`, so \(F(f)\) lies in the
union `P.space`. Restricting the codomain of \(F\) to `P.space` defines
\(L\), and `P.read` composed with \(L\) is \(F\). For each compact
\(K\) and each radius \(r\) satisfying the estimates on `testsOn V K`,
the map \(T\) from `lift_stage` followed by `P.incl r` agrees with the
restriction of \(L\), as both have the same underlying families. This is
the factorization required for every admissible pair \(K, r\). Since
`P.incl r` is continuous for the inductive limit topology, every
restriction of \(L\) is continuous and the criterion gives continuity of
\(L\). Finally, an element of `P.space` is determined by its underlying
family, so any continuous linear lift \(M\) with `P.read.comp M = F`
equals \(L\), which proves uniqueness.
