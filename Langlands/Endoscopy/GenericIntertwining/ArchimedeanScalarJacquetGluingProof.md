# Assembling a Jacquet family from scalar continuations

`SmoothModel.scalarJacquetGluing` proves `SmoothModel.ScalarJacquetGluing`.
It separates the analytic gluing and equivariance arguments in Jacquet
continuation from the construction of the individual scalar extensions.
The hypotheses allow the cones of agreement with the integral to depend on
both the compact profile and the translated cone being considered.

## Comparing the scalar functions

The translated cones cover the exponent space. For a given exponent there
are only finitely many positive roots, and each root has a unique trace
dual, so a sufficiently small real threshold works for all the inequalities.
On every complex affine line the inverse image of a cone is convex.

Two functions analytic along lines on a cone agree there if they agree on a
deeper cone. Join any point of the first cone to a point of both cones by a
complex affine line. Agreement on a neighborhood of the second point gives
agreement at the first by the one-variable identity theorem. Intersections
of cones use the larger threshold. Thus the scalar extensions agree on all
overlaps and give an entire function along each line. Applying the same
argument to the original integral, analytic by `Flat.analytic_jacquet`,
gives agreement on the full cone of absolute convergence.

## Linearity and the character law

Use `flatTransport` to put all the sections in the fiber at exponent zero.
On the convergence cone the integral defines a linear Whittaker functional
by `integralFunctional` and `jacquetIntegralWhittaker`. The scalar identities
for addition and scalar multiplication extend by uniqueness. Transporting
the resulting linear forms back to the varying fibers gives analyticity on
all flat sections, since their compact profiles are constant.

For a specified exponent choose a line through it at parameter zero that
reaches the convergence cone at parameter one. Pull the family of forms
back to the fixed fiber over the start of the line. On the open inverse
image of the cone the forms are continuous by `continuous_of_integral` and
continuity of flat transport. The smooth space for unitary data is barrelled,
so `ContinuousForms.propagate` gives continuity everywhere on this line.

Translation of a flat section can vary in the compact model. For a fixed
group element, `ParameterLine.moderateFlatAction` supplies weak holomorphy of
this translated section on the disk of radius two around zero.
`moving_pairing` gives holomorphy of its pairing with the varying forms.
The character identity holds near one by agreement with the integral, so
the identity theorem on the disk gives it at zero. This proves equivariance
at the specified exponent and completes the construction of `EntireJacquet`.
