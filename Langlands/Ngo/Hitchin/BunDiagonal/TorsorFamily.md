# Equivariant families and pullback isomorphisms

This comparison links `FppfTorsor.Twist.Family` with `FppfTorsor.Hom` for the same left group action on two torsors. It is derived directly from the definitions of the two types of arrows and the pullback adjunction.

For a scheme `A` over the common base, `familyMap` evaluates the family on the universal point of the pullback of the source torsor to `A`. The pullback adjunction sends this evaluation to a map between pullbacks. Naturality gives the same evaluation rule on all points. The adjunction respects the group actions, so equivariance of the family gives equivariance of the map. The lemma `EquivariantMap.toHom` then supplies invertibility.

In reverse, `arrowFamily` takes a point of the source torsor and a parameter in `A`, lifts the pair into the pullback, applies the arrow and projects. Uniqueness of lifts gives naturality. Viewing the test as an `A`-scheme and lifting the group element as well proves equivariance. Evaluation on arbitrary points and on the universal point proves the inverse identities of `familyEquiv`. The projection formula `familyMap_refine` compares the maps along a refinement of the parameter by applying naturality of the original family to the map of total spaces.
