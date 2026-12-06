# Exponential coordinates from a projective morphism

Let `f` be a morphism from a complex abelian scheme to projective space with a holomorphic lift `θ` to everywhere nonzero homogeneous coordinates along the given exponential `u`. On the inverse image of the chart where `Xᵢ` is nonzero, `pullbackProjectiveFrame` restricts the pulled-back `Xᵢ` to a frame of the pulled-back twist. Its transition to the frame for `Xⱼ` is the pullback of `Xⱼ / Xᵢ`, evaluated along the exponential as the ratio of the two homogeneous coordinates.

For a complex integral alternating form `F` on `u.periodLattice` and a function `α` with `‖α l‖ = 1` for every period `l`, assume the homogeneous lift satisfies `θ (z + l) = appellHumbertFactor F.realForm α l z • θ z` for every `l` and `z`. Then `exists_coordinate_pullbackProjectiveTwist` gives a coordinate `c : ExponentialCoordinate u (pullbackProjectiveTwist f)` with `c.IsAppellHumbert F α`.

The proof multiplies the evaluated coefficient of a local section in a projective chart frame by the corresponding homogeneous coordinate. The transition identities extend these values to arbitrary frames, and the frame construction of `ExponentialCoordinate` gives holomorphic coordinates for all local sections. The two points `z` and `z + l` have the same image under the exponential, so the evaluated coefficient in a fixed frame is periodic and each local section inherits the factor of the homogeneous lift.

This realizes the local description of the pullback of the hyperplane bundle used with the theta map in Mumford, *Abelian Varieties*, Chapter I, §3. The frame and evaluation arguments concern the actual algebraic pullback.
