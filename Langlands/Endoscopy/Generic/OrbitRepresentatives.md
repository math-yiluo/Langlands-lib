# Choosing representatives with one prescribed value

Consider a subgroup of the units of a ring acting on a set $V$ and a
map $M$ from $V$ into the ring that intertwines this action with
conjugation. Assume there are finitely many orbits on the locus where
$M(x)$ is nilpotent. Fix $n$ and restrict to the further condition
$M(x)^n\ne0$. Suppose that each such $x$ can be moved to a point
satisfying a predicate $Q$, and fix one such point $X$ satisfying $Q$.

`OrbitRepresentatives.choose` selects a finite family of points satisfying
these three conditions, with $X$ as a specified entry. Membership in
exactly one of their orbits characterizes the restricted locus.

Conjugating powers of $M(x)$ proves invariance of the restricted locus.
Use the range of the orbit map on its points satisfying $Q$ as the
index set. It is a subset of the finite range on all nilpotents.
Choose a preimage at every index, overriding the choice at the orbit of
$X$ with $X$ itself. Existence follows by moving to a point satisfying
$Q$, and equality of orbits gives uniqueness of the index.

This isolates the choice argument in the regular nilpotent calculations
for the unitary and even special orthogonal groups in AGIKMS D.1.2 and
D.3: `evenRepresentatives` and `unitaryRepresentatives` apply it with the
adjoint actions on the respective Lie algebras.
