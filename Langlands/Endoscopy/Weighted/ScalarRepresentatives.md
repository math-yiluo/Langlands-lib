# Scalar extension up to rational Levi conjugacy

The chosen representative of a rational class after scalar extension may
be conjugate to the extended representative by a rational point $n$ of the
upper Levi. Then the corresponding ambient coset must also be translated
on the left by the image of $n$.

`LocalLieFamily.leviPoint` takes the endpoint of the chosen transporter in
the Lie algebra of the Levi. Its image by the differential of the Levi
inclusion is the point in the ambient orbital integral by `GeometricLie.point_eq`.
`LeviExtension.leviLie` extends the coefficients of this endpoint and applies
the differential of the Levi identification. In `lie_inclusion` the square
of differentials commutes by `Lie.kernelFieldExtension_target` and the chain
rule `Lie.targetMapLinear_comp`. Thus `TorusAlignment.point_conjugate` turns
a relation between Levi endpoints into the corresponding relation on ambient
points, using `GeometricLie.target_smul`.

Suppose the hypotheses on orders, the model isomorphism, and the torus
alignment are as in `ScalarUnits`. Write $j$ for the upper Levi embedding,
$E$ for the scalar extension and $y$ for the lower ambient Lie point. If the
upper point is $j(n)\cdot E_{\mathrm{Lie}}(y)$, then
`TorusAlignment.weightedUnit_conjugate` identifies the weighted units at
$j(n)E(g)$ and $g$ for every lower rational group element $g$.

Indeed, `LocalLieFamily.weight_levi_mul` specializes `LocalOrbit.weight_change`
to remove $j(n)$ from the Arthur weight by translation invariance of volume.
`TorusAlignment.weight_eq` identifies the resulting weight with the lower one.
In the indicator, the inverse translate cancels the extra conjugation, and
`LeviExtension.lie_smul` and `lie_lattice_iff` identify the two lattice tests.
