# Rational vectors and isometries in adelic coordinates

Let $D$ be a rational algebra and $I$ a finite set. The additive space
$V=D^I\times D\times D$ underlies a diagonal block with a hyperbolic plane.
`planeVectorDiagonal` embeds it into the product of its extensions to the
reals and the finite adeles. Injectivity follows from the real component.

The construction extends the row coordinates of `HermitianFrameRow` to
this orthogonal sum. For a finite rational basis $b$ of $V$, transport
its scalar extension through `planeTensorEquiv` and use `joinRow` on the
two sets of coordinates. The resulting `planeRow` is an additive
homeomorphism for the module topologies. The base change formula for the
coordinates of $1\otimes v$ identifies the vector subgroup with the rational
rows via `planeRowIndex` and `planeRow_lattice`.

Suppose $D$ is finite dimensional over the rationals. Taking the entries
of a row gives a continuous injection of the vector subgroup into a finite
product of principal adeles, discrete by `principalAdeles_discreteTopology`.
For any involution and diagonal coefficients, evaluate an ambient rational
isometry on the diagonal images of a finite rational basis.
`extendPlaneIsometry_tmul` places each value back in the discrete vector
subgroup. Evaluation is continuous by `continuous_pairingIsometry_eval`,
and agreement on the basis gives equality of rational linear maps. This
proves `isDiscrete_planeIsometryDiagonal`.
