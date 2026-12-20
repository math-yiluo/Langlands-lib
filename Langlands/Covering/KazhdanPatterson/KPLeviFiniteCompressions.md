# Cyclic coefficient bounds from local Hecke algebras

`HasLocalHeckeBounds` records two conditions on an action of a restricted
product on a complex Hilbert space. At each place there are arbitrarily
small subgroups with finite-dimensional compressed Hecke algebra. At almost
every place the distinguished subgroup gives a finite-dimensional algebra
acting by scalars.

`HasLocalHeckeBounds.exists_finite` obtains a nonzero vector with finite
cyclic coefficients for a strongly continuous norm-preserving action on a
nonzero space. The level selection follows `KPRestrictedFactorProof`.
Choose a neighborhood whose elements move a fixed nonzero vector by less
than one quarter of its norm. The local bounds allow a product subgroup
whose elements are products of two elements of that neighborhood. The
triangle inequality and unitarity give displacement less than half the
norm, hence a nonzero fixed space by the closed convex hull argument.
`kpRestrictedHeckeBound` gives a finite-dimensional compressed algebra for
this product subgroup.

The deduction `HasFiniteCyclicCoefficients.of_compression` allows the
surjective change of group used to change the distinguished levels. For a
fixed vector $v$ and a bounded intertwiner $A$, the vector $Av$ is fixed
as well. Given a lift $h$ of a group element $g$, the coefficient
$\langle\rho(g)v,Av\rangle$ is the evaluation of the linear functional
$T\mapsto\langle v,TAv\rangle$ on the compression of the action of
$h^{-1}$. Thus all these coefficient functions lie in the image of the
dual of the finite-dimensional algebra. No dimension bound on the fixed
space itself is required.
