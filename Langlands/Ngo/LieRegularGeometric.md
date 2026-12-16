# Lie regularity on a one-point parameter scheme

`LieRegularGeometricStatement` compares the regularity test at an underlying
scheme point with the dimension of the stabilizer of the actual family.
It applies to a parameter scheme with a point \(t\) and at most one
underlying point, in particular to a geometric point.

For a split pinning, membership in `lieRegularSet` is equivalent to
dimension equal to the rank of the character lattice of the pinned torus.
Membership in its interior `lieRegular` implies that equality. For the
adjoint action in good characteristic the converse holds as well.

This relates the regular open in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §2.1, to the geometric regularity used for the
centralizers in §2.3, p. 32.
