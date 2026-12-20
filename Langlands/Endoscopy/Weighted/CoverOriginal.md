# The original integral and its expansion on all faces

Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009),
§§4.3–4.4, pp. 142–147, restricts a twisted weighted unit integral to
the connected centralizer and then passes to the simply connected
cover of its derived group. This module performs the integral
comparison for a family of surviving classes in Jordan coordinates.

## The original distribution

`Level` specifies the compact subgroup, the twisted coset, the Levi in
the chosen coordinates, and triviality of the character on the
original connected stabilizer, the compact subgroup and the image of
the cover. `Level.weight` pulls back the actual twisted Iwasawa height
function of the arrangement along the inverse coordinate change and
evaluates the twisted weight. On the left, translation by a Levi
element preserves the centered vertices. Positivity of the actual
heights and the volume formula for the weight therefore give left
Levi invariance. Right compact invariance follows directly from that
of the heights.

`Level.integrand` uses this weight on the quotient at the original
representative. `Level.Evaluation` is the hypothesis that for every
locally constant compactly supported test the integrand is integrable
and the given distribution equals its integral multiplied by the
twisted discriminant factor of `JordanPoint.action`. This hypothesis
involves only the group integral. It contains no comparison with Lie
orbital integrals.

For fixed Lie orbit measure, the image under the closed embedding
determines the subgroup measure at the moved point. Conjugation then
determines the subgroup measure at the original point. Uniqueness of
compatible quotient measures gives `OrbitPair.unique`.
`Level.evaluation_iff` combines this with existence to show that it
suffices to check the distribution with one such pair.

## Common expansion

`Level.unitData` uses the ambient Lie algebra, the differential at the
Jordan point, the actual height space and the orbit pair.
`Level.classPoint` supplies the comparisons for the restriction from
`CoverJordan`, the Levi facts from `CoverLevi` and the normalization
at each representative over the class. The weight comparison here
just cancels the change of coordinates and its inverse.

`original_expansion` chooses the face heights, then the common cover
and face measures by `ClassChart.choose_faces`. It constructs the
orbit pairs, applies the preceding construction, and invokes
`ClassPoint.expansion` with `cellFace` and `classIntegral`. Thus it
obtains `IntegralExpansion` for all choices of the Lie transfer
factors with the same measures, heights and class indexing.

Besides the original distribution hypothesis, this result requires
`ToralOrbitClosedStatement`, `CoverLieProjectionStatement`,
`CoverReductionStatement`, `CoverTorusMeasuresStatement`, exponential
decomposition, the comparison for the regular presentation and the
specified Jordan and class charts with `Level` and agreement of the
transported original subgroup measures at equal labels. It does not
establish the transfer factor expansion.
