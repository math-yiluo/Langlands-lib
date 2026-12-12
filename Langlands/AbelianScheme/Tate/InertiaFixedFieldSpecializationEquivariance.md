# Equivariance of reduction over the inertia fixed field

An absolute Galois automorphism acts on a geometric point of a group
scheme by precomposition. For an abelian scheme the theorem
`rationalMonodromy_pointPrecompositionAut` identifies the monodromy of
this loop on its rational prime Tate module with the Tate map of
precomposition. The proof checks each prime-power torsion kernel and
extends the resulting equality from integral to rational scalars.

The geometric generic and special points of the strict trait are
compatible with the automorphism of the integers of the inertia
fixed field. On the generic side this is restriction of the field
automorphism. On the special side it is compatibility of reduction
with the residue action. Precomposition with the geometric special
point gives `inertiaFixedFieldReductionOfPoints`, and the commuting
square gives its equivariance. Applying `rationalPointMap` gives the
same identity on rational Tate modules.
