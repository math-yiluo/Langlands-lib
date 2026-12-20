# Heights on the quotient of a face Levi

J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§4.4, pp. 146–147, evaluates each weight of the descent formula on a
Levi coordinate of the covering group. The purpose of `heightRow` is to
supply exactly these weights in `RationalLie.CellRow`, which takes a
family of vertices on a stabilizer quotient and uses the volume of
their convex hull. This is a construction from `TwistedHeightData`,
the hull formula `weightHull` and the comparison of heights on a cover.

## Translation and volume

For a chamber $p$ let $v_p(g)$ be the orthogonal projection of
$-H_p(g)$ onto the full relative space. Choose a base chamber $p_0$
using `exists_regular_point`. The family `centered` is

$$
   p\longmapsto -v_{p_0}(g)+v_p(g).
$$

By `height_mul`, multiplication on the left by a Levi element shifts
all heights by the same vector. The translation cancels in `centered`.
Right multiplication by an integral element preserves every height.
`quotientVertices` uses the left invariance to descend along a group
map whenever the subgroup defining the quotient maps into the Levi.

The volume uses Euclidean measure on the relative space. Theorem
`arthurWeight_add_const` removes the translation. For a root set with
Levi space and a positive orthogonal set of negative heights,
`weightHull` identifies the volume with the regular chamber limit.
`CellPoints.heights` uses these vertices with the given Lie points,
closed stabilizers and normalized group measure.

## Application to the centralizer cover

`CentralizerCover.TorusModel.Cell.InLevi` requires that the ambient
stabilizer of each Lie image be contained in the image of the common
Levi $R_{\mathrm{sc}}$. Equivariance of the Lie embedding and cancellation
of the inclusion of the face Levi then put the cell stabilizer in the
required subgroup. The equality of levels in `Cell.level_iff` supplies
the right invariance condition for `heightRow`.

`heightRow_weight` assumes positivity of the negative heights at the
corresponding point downstairs. It transports positivity along
`LeviCoverHeightData.height_map` using the isometry and comparison of
roots and Levi spaces, then applies `centered_weight` on the covering
Levi. This proves the individual volume comparison without assuming a
volume identity for that row.
