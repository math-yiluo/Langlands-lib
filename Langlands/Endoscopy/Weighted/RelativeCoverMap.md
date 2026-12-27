# Relative pinning scalar and change of cover

The geometric and Weil cochains in Mœglin–Waldspurger I.6.3, p. 160, and the normalization comparison (13), p. 164, motivate this calculation. It applies, for example, to comparing choices of a covering group for a Levi when a map of the indicated kind is available. The calculation works on one root diagram and keeps its semisimple point fixed.

`RelativeCoverMap` uses a map of geometric torus complexes and an equivariant group homomorphism in rational pinning coordinates. It requires compatibility of the torus embeddings, both based normalizer words and the two coroot products. The discrepancy of the conjugators can change by a torus element, with the corresponding change in the adjoint point. There is no requirement that the whole stabilizer on the receiving side lift to the source. The two Lie splittings may refer to different groups.

`cochain` strips the coroot products from each relative cochain using `LieSplitting.normalizers`. The two stripped words match under the homomorphism up to the boundary contributed by the discrepancy. Injectivity of the receiving torus embedding and cancellation of the transported coroot products restore the full cochain. Together with the point equation this gives a total boundary.

`WeilCoverMap` uses a map in the reverse direction, preserving the first lift and carrying the second up to twisted conjugation by a torus element. Its adjoint point must transform by the same element, with the indicated torus commutation. Expanding the quotient of lifts and using the Weil torus action gives the degree-zero change. Commutation and the differential give the degree-one change.

For regular relative cochains and pairings natural for these two complex maps, `RelativeCoverMap.pairing` removes the two boundaries on cycles and applies naturality. `relativeConstant` retains the common leading product and type-three correction and gives equality of the resulting complex scalars. This is conditional on the compatible maps and pinning data.
