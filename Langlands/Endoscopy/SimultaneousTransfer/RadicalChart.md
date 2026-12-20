# Identifying the rational radical with its parabolic chart subgroup

For `L : LeviCoordinates α β` over a field with a Hausdorff topology, `LeviCoordinates.radicalEquiv` is the topological group isomorphism

$$U(F)\longrightarrow L.\mathrm{chart}.U,\qquad x\longmapsto i(x),$$

where $i$ is the composite of `L.radical` and `L.incl`. The topology is the rational point topology, with the ambient and Levi schemes affine and an affine instance for the radical scheme. The latter follows from `isAffine_of_isAffineHom L.U.X.hom`.

The construction uses two properties of the Levi datum. First, $i$ is a composite of closed subgroup inclusions, so `isClosedEmbedding_rationalPointMap` makes its map on rational points a closed embedding. Second, `L.range` identifies its image with the chart subgroup. Restricting the codomain gives a bijective homomorphism. Continuity of the inverse follows from the induced topology, since composing that inverse with the original inclusion gives the subtype inclusion of the chart subgroup.

## Compatibility with the action

`rationalTwist_ad_eq` computes the adjoint automorphism at $p$ on rational points as the map induced by `adjointAt α p`. Indeed, the defining left-action equation for its value $g$ on $x$ is $gp=p\alpha(x)$, and the inner automorphism after $\alpha$ sends $x$ to $p\alpha(x)p^{-1}$. This calculation works over any field. Applying it at $p=L.\mathrm{chart}.j(y)$, the chart restriction axiom and `L.square` give `adU_radicalEquiv`. Applying the forward map to the inverse identity then proves `adU_symm_radicalEquiv`.

`expCoordinates_of_rational` transports coordinate data from $U(F)$ to the chart subgroup. It assumes the linear identification, the homeomorphism, the identity and inversion laws, the forward and inverse action formulas, and the stable filtration with its multiplication congruence as in `ExpCoordinates`, all with the rational radical in place of the chart subgroup. Compose the homeomorphism with `radicalEquiv` and use the two action identities. Multiplicativity and cancellation of this equivalence in the coordinate of a product leave the filtration congruence unchanged.
