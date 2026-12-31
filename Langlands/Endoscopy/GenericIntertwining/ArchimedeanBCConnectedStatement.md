# Connectedness of complex split groups in types B and C

`BCConnectedStatement` asserts that both `Sp(2n, ℂ)` and `SO(2n+1, ℂ)` in
the matrix models `SplitBC.points` are connected in the usual topology for
every natural number `n`, including zero. For the orthogonal family the
determinant-one condition is part of the definition of the group.

This is the connectedness hypothesis for applying
`RealReductiveGroup.isInnerType_of_connectedSpace` to `bcComplex` in tempered
representation theory. In the symplectic case `SplitBC.blockForm` and the
symplectic block factorization reduce the assertion to connectedness of
matrix spaces and `GL(n, ℂ)`. In the odd orthogonal case it specializes
connectedness of the complex special orthogonal group of a nonsingular
symmetric matrix.
