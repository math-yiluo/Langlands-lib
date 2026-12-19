# Central projection on a pair of integral models

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.7,
pp. 157–158, compares the two \(r\)'s before passing to the stable
functions. `ModelComparisonStatement` specializes that step to the
integral models used with the two projections on p. 172. It is a
derived, conditional statement.

`ModelField` fixes a local field \(F\), a field \(E\) for evaluating
characters, the embedding and the two rings of integers. The valuation
on \(E\) induces the specified integer ring in \(F\).
`ProjectionNode` uses a morphism \(q:H\to G\) of affine models.
The acting groups are identified with their \(F\)-points, their actions
with the adjoint actions, and the homomorphism on points with \(q(F)\).
The Lie map is the differential of this same morphism on dual-number
kernels. The ambient Lie space has the Hausdorff locally compact
topology of a topological vector space and the identity cotangent
module is finite over the integers.

The node has the two `LieSide` data and all the geometric hypotheses of
`LieSide.Comparison`, including regularity, a geometric central
factorization, rational generation modulo the cover, compatibility of
Iwasawa data and the identification of measured real weight spaces.
The ambient rational orbits are closed. The quotient measures at
matching representatives have `NormalizedHaar` data once the
stabilizers have been identified. These are hypotheses on the models,
actions and normalizations. Their existence for arbitrary group
schemes is outside the statement.

The initial torus has based datum \(D\). Its cocharacters on the
covering side form the **initial** coroot lattice, also at an induced
node. The integral cotangent generators satisfy `CoverCoordinates` on
the Lie kernels over \(E\). Root directions outside the indicated
subsystem have zero generators. After conjugation by \(q(h)\) for a
geometric point \(h\in H(E)\), the input has character values \(x\)
and zero root coordinates. The translating vector \(z\) has the
specified central coordinates and is fixed by the geometric adjoint action.
The geometric projection sends the covering base point to the original
one. No integrality of \(z\) or \(h\) is assumed.

The regular centralizing torus may be ramified. The geometric
conjugation serves only to evaluate the semisimple argument in the
chosen split torus. One need not diagonalize the rational base point
in integral coordinates. All tests on orbits still use the original
models over the integers of \(F\).

The additional premise `RetainsUnit x` is the valuation and lattice
criterion of `ProjectedUnit`. It is designed to be discharged for
both arguments from the one positive input on p. 172. The conclusion
identifies the toral splitting, gives positivity of both components,
vanishing of covering root coordinates after conjugation by \(h\),
integrality of \(z\), and
gives
\[
  z+dq(y)\in\mathfrak g(\mathcal O_F)
       \quad\Longleftrightarrow\quad y\in\mathfrak h(\mathcal O_F)
\]
for every covering tangent vector. Finally the class sums
`original` and `cover`, using the unit tests of the respective
integral models and coefficient one, agree.
