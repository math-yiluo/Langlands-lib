# Unramifiedness from the signed roots of a cover

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, VII.5.2 (1), (4), pp. 814–817, uses the simply connected
covers of the two derived groups and studies the action of inertia.
VII.5.9, p. 830, applies the conditions of VI.5.6, pp. 697–699,
to the resulting nonstandard triple. `DescentPinnedInertiaStatement`
isolates a sufficient group-theoretic implication for the unramifiedness
condition, applicable separately to either member. This is a derived
statement and this file gives no proof.

Fix a finite place and an embedding of algebraic closures as in
`Geometric.ClosureMap`. The hypothesis fixes **every signed root**
under the ordinary Galois action of the restricted local inertia group
on the datum of the specified torus. The group is assumed quasi-split
and simply connected in the semisimple sense. In a `Triple` these
hypotheses come from `first`, `second`, `sc₁` and `sc₂`.

The reason to use signed roots is that their coroots generate the
cocharacter lattice in the simply connected case. Fixing the indices
therefore fixes both torus lattices. Transport along the embedding and
descent of characters to the inertia fixed field should give a split
maximal torus there. Quasi-splitness passes to the completion.
Together these are `Nonstandard.Unramified`. The second conclusion,
`DescentGeometry.HasModel`, makes explicit the reductive integral model
provided by `Conventions.unramifiedModel` for that same base change over
the valuation ring. It makes no choice of hyperspecial subgroup, measure
or test function. Establishing the signed root hypothesis for a descent
row is a separate issue.
