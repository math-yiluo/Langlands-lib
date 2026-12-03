# The unit of the classical inverse image adjunction

Let \(X\) be a scheme locally of finite type over \(\mathbb C\), and
let \(R\) be a commutative ring. The comparison adjunction relates
small étale \(R\)-module sheaves on \(X\) to ordinary \(R\)-module
sheaves on \(X(\mathbb C)\). In this setting the complex geometric
stalks detect equality and invertibility of étale sheaf maps. The
natural stalk identification `inverseImageStalkIso` therefore makes
classical inverse image faithful and conservative. Faithfulness of
this left adjoint makes the unit \(F\to\epsilon_*\epsilon^*F\) monic
for every étale \(R\)-module sheaf \(F\) on \(X\).

`unitOnSections` evaluates the unit on an étale object.
`isIso_unit_of_local_lift` gives a criterion for surjectivity on stalks.
Represent a germ of \(\epsilon_*\epsilon^*F\) by a section on
an étale object with a lift of the complex point. A local lift of that
section through the unit on an étale refinement gives a germ of \(F\)
with the prescribed image. Thus the unit is epimorphic on the complex
geometric stalks. It is also monomorphic on those stalks, and they
jointly detect isomorphisms.

The criterion isolates the local section lifting needed for the unit
used in SGA 4, Tome 3, Exposé XI, Théorème 4.4(i), printed pp. 74–75
(PDF pp. 77–78, `sga4-1973-tome3-deligne-xvii-original-scan`).
