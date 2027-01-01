# Orthogonality of the Borel and its positive unipotent radical

`Langlands.Ngo.Local.DiscBorelOrthogonalStatement` concerns a split pinned
reductive group over a field $k$. Fix finite Lie coordinates and a matrix
$S$ over $k$ such that $M^t S M = S$ for every adjoint matrix over every
commutative $k$-algebra, extending the entries of $S$ to that algebra.
For each such algebra $A$ the pairing $b^t S z$ then vanishes when $b$ is
in the Lie algebra of the positive Borel and $z$ is in the Lie algebra of
its unipotent radical. Both subgroup functors are taken with respect to
`p.positiveGm`. Symmetry and nondegeneracy are unnecessary.

This is a derived lemma for the fixed flag dimension problem in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.7, pp. 46–47.
The weight description in `DynamicLieStatement` gives nonnegative
weights in the first variable and strictly positive weights in the
second. Adjoint invariance forces every pairing of these weights to
vanish, and the tangent spaces of the represented subgroups commute
with scalar extension. In particular the lemma applies to the invariant
matrix in `DiscFlagDirectionsStatement` when testing pairings on the
special fibre of a flag lattice.
