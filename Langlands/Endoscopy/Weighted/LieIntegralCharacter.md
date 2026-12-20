# The Lie multiplier on the integral torus

For a matching chart, an ambient root inclusion and an equivariant
closed torus chart in the integral model, `LieIntegralChart.character`
is a homomorphism from `integralTorus` to $\mathbb C^\times$. It uses
the stable Lie orbit factor of the matching chart. This realizes the
adjoint multiplier in the setting of the compact conjugations in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 155.

`LieOrbitFactor.pullCharacter` works for any group mapping to the adjoint
quotient with rational adjoint image. It evaluates the adjoint character
on a lift. Two lifts differ by a central element, so `adjointCharacter_eq`
gives the same value on both. In particular the product of two lifts can
be used to evaluate the character of a product.

To apply this construction we recover geometric torus coordinates of
integral points by `coordinates` and project to the adjoint quotient by
`projectRoots`. In `LieMatchingChart.projectRoots_lift` we extend the
root values to a point of the pinned torus over the algebraically closed
field. The point and each of its Galois conjugates agree on roots by
equivariance of the root inclusion and fixedness of the ambient point.
Their images under the pinning therefore have the same adjoint class.
This proves the required rationality and gives `character_eq` for any
lift of that class.

`factor_smul` gives the forward character for a rational group action
agreeing on integral torus points with the indicated adjoint action.
`factor_inv_smul` only requires the ambient torus action with its adjoint
compatibility. Applying `factor_adjoint` to a lift for the inverse element
gives the inverse character for inverse conjugation. Both formulas apply
to every point, including points where the Lie factor vanishes.
