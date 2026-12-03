# Classical inverse image on the local-homeomorphism site

For a scheme `X` locally of finite type over `ℂ` and a commutative ring
`R : Type`, `inverseImageExactFunctor X R` packages the classical inverse
image from the small étale site of `X` to the ordinary opens of `X(ℂ)`.
Both categories use sheaves valued in `ModuleCat.{0} R`.

The full classical site functor pulls a point of the local-homeomorphism
site back to a point of the small étale site. The affine étale objects
suffice for initial smallness of the pulled-back category of elements.
Indeed, their covering sieve remains covering under the classical site
functor. The point axiom gives a lift through an arrow in the image
sieve, which factors through the image of an affine étale object.

The inverse image followed by extension from opens to local homeomorphisms
is left adjoint to restriction along the full classical site functor. The
proof composes the inverse-image adjunction with the opens equivalence
and cancels that equivalence on the right. Uniqueness of left adjoints
then identifies this composite with the full-site sheaf pullback.

For sheaves of modules, taking the stalk at a site point preserves finite
limits by exactness of filtered colimits of modules. Mathlib's
`Point.sheafFiberComapIso` identifies the stalk of the full-site pullback
with the stalk at the pulled-back point. Both stalk functors therefore
make the finite-limit comparison an isomorphism. The ordinary points of
the complex-point space detect isomorphisms of sheaves on the
local-homeomorphism site. This gives `inverseImageLocalHomeomorph_preservesFiniteLimits`.
Composing with restriction to the opens and
cancelling the equivalence gives the finite-limit property for
`inverseImage`. Adjointness gives its finite-colimit property.

This proves exactness for the classical inverse image of the comparison
morphism described in J. S. Milne, *Étale Cohomology* (1980), III §3,
printed p. 118 (one-based PDF p. 132).
