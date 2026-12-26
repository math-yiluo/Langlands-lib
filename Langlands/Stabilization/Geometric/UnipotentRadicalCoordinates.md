# Comparing algebraic parameters with the radical subgroup

In the measured induction of J. Arthur, *A stable trace formula I.
General expansions*, §1, pp. 18–19, (1.4), and §2, pp. 30–34, the radical
integral uses Haar measure on a subgroup of the target height group. The
open-intersection criterion uses the product of the coefficient points
of a geometric unipotent radical. This comparison allows the same Haar
measure to be used in both descriptions.

`GlobalKGroup.coefficientHom` equips `coefficientImage` with its group
homomorphism structure. For a closed immersion from an affine group
scheme its map on coefficient points is a closed embedding. At each
place one composes the closed embedding on affine points, the scalar
extension homeomorphism and the isomorphism to the chosen local
component. The product of these maps is still a closed embedding.

For a parabolic integral, `LeviInduction.Parabolic.RadicalModel` specifies
a rational parabolic with the given Levi and its geometric unipotent
radical. It requires equality of the two images in the full product of
target components. The inclusion of the geometric radical followed by
the parabolic inclusion is a closed immersion. Thus `closed_coordinates`
applies. For an element of the radical subgroup, choose a preimage under
the algebraic map. Injectivity makes this choice a homomorphism
`parameter`. Equality of the ranges gives surjectivity. The composition
with `coordinates` is the inclusion through two subgroups, so `parameter`
is a topological embedding.

`RadicalModel.ae_cells` assumes `UnipotentRadicalCellsStatement` and local
unipotent representatives at the places in question. Push the given
radical Haar measure forward by `parameter`. The resulting measure is
sigma-finite by measurable embedding and left invariant by surjectivity.
Apply the statement to the rational unipotent factor of the source lift
and pull the almost-everywhere conclusion back. The representative
identity in `Parabolic` and the equation for `parameter` identify the
translated point. Invariance under height-group conjugacy puts it in
`LeviInduction.cells`. No independent choice of scale on the algebraic
parameter space enters this argument.
