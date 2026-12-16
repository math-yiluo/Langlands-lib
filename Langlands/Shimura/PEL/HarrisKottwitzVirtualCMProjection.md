# Projection onto the CM summand

`VirtualReference.diagonalEnd_range` applies to an injective frame intertwining the left algebra and right field actions. It allows the target representation to be linear over a different scalar ring. The image of a frame vector under the diagonal projector is a frame vector coming from the scalar extension of the regular field.

To see this, first use tensor induction to show that the two actions together preserve the range of the frame. Idempotence makes the projected vector fixed, so the two field actions agree on it. Intertwining and injectivity then give commutation in the source. The regular centralizer description identifies the source vector with an element of the extended field.

For a `DiagonalIsogeny`, `project` is the projection followed by the inverse isogeny and `embed` the forward isogeny followed by inclusion. Their composites are the projector and the identity, respectively. The projection intertwines the field actions by equivariance of the diagonal isogeny and commutation of the projector with the field. Composing the inclusion with the left action recovers `translated`. These identities allow restriction of functionals to the CM summand before comparing the translated forms.
