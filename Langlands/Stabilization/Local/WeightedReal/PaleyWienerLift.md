# Continuity of elliptic Paley–Wiener families

The analytic step in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), V.1.2, goes from estimates (1) and
(2) on p. 470 to continuity on p. 472. The last paragraph on compact
tests on p. 473 passes from each compact support to the whole test
space. `PaleyWienerLiftStatement` isolates these arguments for a linear
family with values in the coordinates of `Archimedean.PW.Data`.

Let \(X\) be a Hausdorff smooth manifold modelled on a finite-dimensional
real normed space \(V\). Give its complex test functions `testTopology V X`.
For compact \(K\), `testsOn V K` consists of the tests vanishing off \(K\),
with the induced topology. Let \(F\) be complex linear on all tests.
The coordinate \(F(f)_e\) is a function of \(w\) in a complex Euclidean
space whose dimension may depend on \(e\). Write \(d_e\) for `P.size e`.

For each compact \(K\) suppose some radius \(r>0\) works for
`EllipticEstimates` on `testsOn V K`. This means that every coordinate
is entire and the following hold for each positive integer \(N\).

* For each \(f,e\) one has
  \((1+\|w\|)^N e^{-r\|\Re w\|}|F(f)_e(w)|\le C_{f,e,N}\)
  on the whole complex space.
* One continuous seminorm \(q_N\) on the fixed support space satisfies
  \((1+d_e+\|w\|)^N |F(f)_e(w)|\le q_N(f)\)
  for every \(f,e\) and purely imaginary \(w\).

Assume the one-function propagation result `ImaginaryAxisBoundStatement`
from the Paley–Wiener estimates of IV.1.3. Then \(F\) lifts uniquely to
a continuous linear map into `P.Space` with its locally convex inductive
limit topology. For **every** admissible pair \(K,r\) the restriction
factors continuously through `P.Stage r` with the full weighted supremum
seminorms. The common underlying family gives compatibility on overlapping
supports. This formulation lets the radius depend on the compact support.

In V.1.2 one fixes a height cutoff and a Levi and takes elliptic indices
with \(d_e\) the norm of the infinitesimal parameter. The statement treats
the estimates as hypotheses. The construction of the family from weighted
characters, Weyl invariance and the inverse Paley–Wiener transform lie
outside this analytic implication.
