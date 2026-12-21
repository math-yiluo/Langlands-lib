# Convergence on a toral orbit with a finite grade test

`Chart.IsToralVector` says that the extension of a rational Lie vector to the separable closure has coordinates $(X,0)$ in the chart. This is the condition used for each summand in `Inherited.LeadingInput.toral`, after changing the Levi chart by the given geometric element. The two summands lie on the same torus, so linearity puts their sum there as well.

## Closedness of the orbit

`Chart.IsToralVector.semisimple` works in every matrix representation. The chart expresses the extended vector as a conjugate of a tangent vector from the split torus. The latter has geometrically semisimple tangent matrix after base change. Conjugation preserves its separable annihilating polynomial, as evaluation commutes with conjugation. Naturality of the tangent matrix and base change of the minimal polynomial then give separability over the original field. This uses the matrix argument of `LocalFamilyCosets` with the split torus given only over the separable closure.

Semisimplicity is preserved by the Levi inclusion. `Inherited.LeadingInput.closed_orbit` therefore follows from `RationalLie.closed_orbit_semisimple_local`.

## Compact support and the weight

`Chart.Coordinates.locallyConstant_inflate` uses `latticeTopology`. Inside the depth lattice an open fibre of the leading coefficient fixes the value of the test. Outside the lattice its complement is open and the test vanishes.

`Inherited.At.integrable_of_closed` applies to any closed orbit with stabilizer in the Levi and the stated orbit measure. As in `CoverIntegrability`, the orbit map from the left quotient is a closed embedding. The inverse image of the compact lattice is compact and contains the support of the product. The hull volume is locally constant since its pullback to the group is unchanged by right multiplication by the integral points of the base model. Indeed `LocalParabolics.weight_vertices` removes the translation by the first vertex, and each parabolic height has this invariance. The product is thus continuous with compact support and the compatible quotient measure is regular.

`Inherited.LeadingInput.converges` specializes this argument to the sum of the two input vectors, establishing the measurability and integrability used in `Inherited.Centralized.Aligned.sum_positions`.
