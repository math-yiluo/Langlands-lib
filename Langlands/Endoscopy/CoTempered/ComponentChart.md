# Connected charts at full parabolic intersections

This module supplies a form of the rational comparison adapted to the two
exponent implications of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma 7.2.3 p. 125 and Appendix C.1–C.2 pp. 165–168
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

`ClassicalLevi.CutData` retains the point images, contracting scalar
cocharacter, and conjugated standard triple of `ClassicalLevi.RationalData`,
allowing arbitrary standard type $J$. `RationalData.toCutData` forgets the
coatom property. For example, when a split even orthogonal space has Witt
index $n$, the connected stabilizer of an isotropic $(n-1)$-plane can omit
both terminal nodes. The cocharacter must still act as the given scalar on
the GL factor and trivially on the residual factor, with the prescribed
radical as its dynamic unipotent subgroup.

The point and standard Jacquet isomorphisms adapt `RationalMaximal`.
They transport the normalized functor along the specified group and subgroup
isomorphisms, using the inner action to compare the conjugated chart to the
original one. As in `RationalTransportProof`, pulling back a representation
along a continuous group isomorphism preserves and reflects irreducibility
and subquotients. This gives `occurs_point_iff` and `occurs_standard_iff`.
All these arguments apply to each individual triple.

* `finite` transports the canonical standard finite length and exactness
  results by `RationalRealization.finite_of_equiv`.
* `admissible` pulls the finite-length Jacquet module back to the standard
  Levi and applies its admissibility theorem.
* `radical` pulls a compact set back to the standard unipotent group, places
  it in a compact subgroup there using the standard cocharacter, and maps
  the subgroup back.

`ClassicalParabolics.ComponentSystem` records an open index-two subgroup,
the component condition in product coordinates, and closedness of the full
Levi for every specified full maximal proper parabolic. A rational chart is
separate and is used on the subgroup. At one such parabolic,
`ClassicalLevi.Component.occursTwist_iff_constituent` combines the finiteness
results with `ComponentFunctors.length`, `Component.occursTwist_iff` and
`ClassicalLevi.occursTwist_iff_simple`. A twist occurs for an irreducible
full representation exactly when it occurs at the intersection for some
irreducible subquotient of its restriction, with the same test on the GL base.
