# Adelic plane stabilizers and their rational points

For a rational algebra with involution $\theta$, diagonal coefficients $c$
and plane parameter $b$, `adelicPlaneStabilizer` is the product of the stabilizers
of the plane vector over $\mathbb R$ and the finite adeles of $\mathbb Q$.
`planeDiagonal` consists of pairs whose actions on all extended frame tensors
come from one rational stabilizer element. This definition uses only the
pairing and the vector. Composition and inversion preserve that condition.

Given a rational diagonal chart with coefficients $d$ on `Option ι` and
$b+\theta(b)=d(\mathrm{none})$, the remaining coefficients are $c_i=d(\mathrm{some}\ i)$.
For finite-dimensional rational algebras `IsDiagonalChart.adelicPlaneEquiv`
is the product of the two scalar extensions of `planeHomeomorphism`. It carries
the image of `unitaryDiagonal` onto `planeDiagonal`.

This is a consequence of the scalar extension calculation in
`HermitianUnitaryPlane`. The forward inclusion uses `planeEquiv_extendUnitary`
in each factor. For the reverse inclusion, pull the common rational isometry
back through `planeEquiv`. Its images agree with the specified actions on
pure tensors. `extendedFrameTensor_ext` gives equality everywhere by reducing
to the two plane coordinates and each single diagonal coordinate, then using
extensionality for linear maps from a tensor product.
