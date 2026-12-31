# Bundle maps from maps of total spaces

Equivariance of an `Along` map can be expressed using the action on points of the total space. The comparison uses the base change equivalence on group points and its compatibility with a homomorphism. Conversely a map on total spaces preserving projections and satisfying that equivariance condition gives an `Along` map by applying the same formulas to arbitrary points over the base of the torsors.

The map from the original torsor to the new total space factors through the pullback by `Excision.proj_lift`. The factor is equivariant by joint injectivity of the projections. An equivariant morphism between torsors under the same group is an isomorphism by `FppfTorsor.isIso_of_equivariant`. Applying these constructions to `lift_total` gives `lift_bundles`, and forgetting the equality of maps to the underlying schemes gives the required comparison identity.
