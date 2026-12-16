# Scalar actions and maps to the principal inducing line

Let `h : γ.HasThetaStableData Q P δ ν`. On the compact subgroup of the
zero Levi, `mixedCharacter` is the product of `δ` with the determinant
of the **full** nilradical action for `Q`. This is the scalar action
on `principalLine`, by the group formula for the determinant twist and
`liftedCharacter_action`.

On the section of the complex parabolic of `P`, the twisted action adds
the differential of the nilradical determinant to the action of the
real parabolic coefficient. `nilDifferential_split` and
`nilDifferential_realNil` show that this addition leaves the normalized
split action `ν + ρ` and the zero action of the real nilradical unchanged.
The nilradical of `Q` maps to zero under projection and its determinant
differential vanishes by `nilDifferential_nil`, so it also acts by zero.

`intertwines_principalLine` gives a sufficient condition for a linear map
from any module of the mixed pair to this line. It suffices to transform
by `mixedCharacter` on the compact group, satisfy the split relation,
and kill the images of both nilradicals. Indeed, minimality puts every
real zero-Levi direction in the compact algebra. Compose with
`principalLineEquiv` and differentiate the compact covariance along its
one-parameter subgroup. Uniqueness of the derivative gives intertwining
on this direction. `complexParabolicLie_le_of_directions` extends the
identities to the section by linearity, and `exists_mixedSection_add_nil`
then gives the entire mixed Lie algebra.
