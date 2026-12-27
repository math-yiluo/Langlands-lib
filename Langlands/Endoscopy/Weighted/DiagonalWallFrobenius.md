# Canonical Frobenius at a transverse root pair

Suppose the sections are transverse, the parameter is nonzero at the
point below $q$, the ambient Weyl group order is invertible, and
`SimpleWall` holds at $q$ for the root $\alpha_i$.
`wallFrob` is the unique arithmetic Frobenius lift in the decomposition
group which fixes $\alpha_i$ if $i$ belongs to the endoscopic subsystem $S$.
The lift is independent of which root in the pair was chosen.

The construction combines `DiagonalLiftFrobenius` with `DiagonalWallInertia`.
For $i\notin S$ the inertia group is trivial, so the arithmetic congruence
alone determines the lift. For $i\in S$ start with any Frobenius lift and
multiply it by the inertia element whose sign is the inverse of its sign.
This preserves the congruence and gives sign $1$. The ratio of any two
lifts with equal sign lies in the kernel of the inertia character, which is
trivial. Finally the endoscopic criterion in `DiagonalAmbientWall` is the
same for either root, and fixing a root is equivalent to fixing its negative.
This proves `wallFrob_eq_of_wall` by uniqueness.
