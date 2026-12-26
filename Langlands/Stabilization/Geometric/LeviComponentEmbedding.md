# The Levi embedding and the central height conditions

This comparison concerns the domains of the ordinary Levi terms for
J. Arthur, *A stable trace formula I. General expansions*, §1, pp. 13–14,
and §2, pp. 30–34. For the parabolic constant term, the source height
group must embed into the target height group. The Levi subgroup cut out
by the target height condition may contain more points.

For a `GlobalLeviEmbedding` $m$ and a source component $i$, `atComponent`
takes the local Levi map and identifies its target with the localization
of $m(i)$. The localization condition gives the commuting square with
base change. A Levi map factors as the inclusion into a rational
parabolic followed by the parabolic inclusion. Both are closed immersions,
so the local map on points is a closed embedding even after the target
identification. Taking the product gives `componentMap` and its closed
embedding property. Applying the localization square to the scalar
extension of a rational point gives `componentMap_rational`.

`local_height` compares the two heights by inserting one coordinate
into the adeles. The conversion to completion points commutes with the
localized map. On the inserted coordinate one obtains the image of that
point, and on all other coordinates the image of the identity. Naturality
of the adelic character logarithm and summation over the finite place set
then give `height_componentMap`.

Suppose the place set contains every archimedean place and the comparison
`Center` of the central tori is given. The height of a source point in
the height subgroup comes from the real character dual of the source
torus. Transport this witness along the central isomorphism. Functoriality
of the dual maps and the equality of the two composites of central
embeddings prove `Center.map_mem`. The codomain restriction
`Center.heightMap` is a closed embedding by closedness of the two height
domains and the product embedding. The height calculation uses the same
localization argument as the descendant comparison in `DescendantHeight`.
