# Equivalences preserving the linear realization of a real reductive group

Let \(R\) and \(S\) be real reductive groups realized in the same ambient
real algebra. Suppose a topological group equivalence \(e\) identifies their
maps to the units of that algebra.

The exponential membership criterion identifies both Lie algebras as
subspaces of the ambient algebra. The resulting linear equivalence
`lieEquivOfToUnitsEquiv` conjugates the adjoint actions of \(g\) and \(e(g)\),
so the characteristic polynomials agree. The group equivalence carries the
identity component onto the identity component. The least index used to
define the Weyl discriminant is therefore the same on both sides, giving
`weylDiscriminant_toUnitsEquiv`.

The map to the ambient algebra is smooth in the exponential charts.
Smoothness into the realized subgroup follows from the ambient smoothness
criterion for its exponential charts. Composing with the inverse of the
range equivalence gives `contMDiff_toUnitsEquiv`.
