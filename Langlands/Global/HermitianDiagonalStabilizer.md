# Diagonal isometries as stabilizers at nonzero levels

Let the diagonal form have unit coefficients indexed by `Option ι`, with
distinguished entry $a=d(\mathrm{none})=b+\theta(b)$. The two columns
$(1,b)$ and $(1,-\theta(b))$ in the hyperbolic plane have pairings $a$
and $-a$ with themselves and are orthogonal. The decomposition from
`HermitianPlaneExtension` gives coordinates in which an isometry of the
diagonal form acts on the first summand and fixes the second line pointwise.
`diagonalStabilizerEquiv` obtains the full stabilizer from
`planeStabilizerEquiv` by identifying the coefficient functions.

Both directions are continuous in the general linear topology. For the
forward direction evaluate on a decomposed vector. For the inverse, evaluate
on a vector with last coordinate zero in the decomposition and then project
back to the diagonal summand. The linear changes of coordinates are continuous
in the module topology.

The decomposition commutes with extension on pure tensors. Consequently the
real and finite product `adelicDiagonalStabilizerEquiv` takes the image of
`diagonalIsometryDiagonal` onto `planeDiagonal`, by uniqueness of scalar
extension and surjectivity of the rational equivalence. Applying
`HasFiniteHaarDomain.map` transfers finite covolume to the stabilizer. In
particular, for nonzero rational level $i$ over a division algebra, take
$b=-i/2$ and new coefficient $-i$, using `planeParameter_level`.
