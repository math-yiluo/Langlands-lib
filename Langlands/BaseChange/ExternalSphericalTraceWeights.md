# Spherical weights for external tensor traces

`Langlands.Hecke.integratedAction_corner_eq_smul_unit` is an operator
identity for a smooth complex representation of a topological group with a
Haar measure and the Hecke corner of a compact open subgroup. A corner test
acting by a scalar on the vectors fixed by the subgroup has integrated
operator equal to that scalar times the integrated operator of the
normalized corner unit, which is the projection onto the fixed vectors. The
proof factors the test by the unit of the corner and restricts the first
operator to the image of that projection.

`ExternalSphericalTraceWeightsStatement`, proved by
`externalSphericalTraceWeights`, concerns a finite family of
second-countable, locally compact, Hausdorff, totally disconnected groups,
each with a Haar measure and an admissible complex representation.
Admissibility is essential: it makes the integrated operators on the
external tensor of finite rank, so the traces below are defined. For each
factor fix a compact open subgroup and a test in its Hecke corner which acts
on the vectors fixed by that subgroup by a displayed scalar. The reference
tests are the normalized corner units for the same measures. With the
product Haar measure on the product group and an arbitrary complex-linear
endomorphism \(A\) of the external tensor, the twisted trace of the pure
tensor of the given tests against \(A\) equals the product of the scalars
times the twisted trace of the pure tensor of the corner units against
\(A\). The endomorphism need not respect the tensor factors; it may permute
them.

For a finite product of local groups, integration of a pure test on an
external tensor representation is the tensor product of the factor
operators (`integratedAction_external_tprod`). The first identity and
multilinearity give the product of the individual spherical scalars times
the tensor product of the unit projections, before \(A\) is composed.
Linearity of the finite-rank trace gives the statement.

This is an internal operator calculation in the Library's Hecke modules. It
supplies the spherical weight of a grouped local factor in the separation
of Hecke eigenvalues used for the comparison (6.5) of Arthur–Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter 1, §6.3, printed pp. 55–57.
