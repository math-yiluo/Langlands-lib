# Scalar extension of function Čech cochains

For a finite affine cover of a separated scheme over `Spec R`, the cover of
its actual scalar extension to an `R`-algebra `T` uses the inverse images
of the original opens. It is indexed by the same chart indices, and inverse
image commutes with tuple intersections. The cochain pullbacks
`scalarPullFunctions` take sections along the actual projection. They are
semilinear along the algebra map and commute with the signed Čech sums.

The affine section ring equivalences on the tuple intersections give
`scalarFunctionCochainEquiv` in every degree, since tensoring commutes with
a finite product. On a pure tensor the result is the semilinear cochain
pullback multiplied by the given scalar in `T`. The equivalences respect
the Čech differential.

Let `a` be an endomorphism of `X` over `Spec R` with a chosen index
assignment `β` such that `a` maps each chart `Uᵢ` into `U_{β(i)}`, that is,
`Uᵢ ≤ a ⁻¹ᵁ U_{β(i)}`, and let `a'` be an endomorphism of the scalar
extension over `Spec T` commuting with `a` along the projection.
`scalarCover_le_preimage` shows that the same assignment `β` is compatible
with `a'` on the inverse-image cover. Composition of section maps shows that
the scalar pullbacks, and hence the cochain equivalences, intertwine the two
function cochain pullbacks defined by this assignment
(`scalarPullFunctions_pullFunctions`, `scalarFunctionCochainEquiv_pullFunctions`).
