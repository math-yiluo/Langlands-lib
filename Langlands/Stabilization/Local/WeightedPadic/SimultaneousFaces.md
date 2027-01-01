# Simultaneous relative weights

Assume `BlockRegularityStatement` and `CentralVanishingStatement` for the
smallest Levi's parameter space. In the setting of `DescentGeometry`,
assume a full lattice for this Levi, a unitary ambient character and an
admissible character on the smallest Levi.

For every ambient test $f$ there exists an upper bound for the open
level $K$. Given any such sufficiently fine level, normalized face data
$H$ for $f$ and tempered inducing datum $\tau$, there is a dense open
set of twists $\nu$ on the smallest torus. At each of these twists one
regular composite compression $A$ at level $K$ satisfies
$$
\operatorname{faceWeight}(A.\mathrm{raw},S_Z)=H.\mathrm{value}(\tau,Z,\nu)
$$
for every indexed Levi space $Z$, including those with vanishing
determinant factor. The right side uses the given weighted family of
the face Levi on the normalized constant term of $f$.

This is the relative part of the common germ assertion of rational
descent. It is an internal consequence of comparing aligned face traces,
changing base chambers while preserving the face weights, and taking a
finite intersection of regular sets. The compression is shared by all
faces at a given twist. The comparison with induction in stages is a
separate question.
