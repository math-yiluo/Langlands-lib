# A real parabolic inside the Levi of a theta-stable parabolic

Let `Q` be a theta-stable parabolic and `P` a real parabolic pair of its
Levi. The pair `Q.mixedPair P` has Lie algebra the inverse image of the
complexified Lie algebra of `P` under the projection of `Q`. Its compact
group is the maximal compact of the zero Levi of `P`. The compact Lie
algebra and the tangent relation are transported by `mixedSectionLie` from
`P.realParabolicPair`.

This construction allows restriction and coinduction through the smaller
parabolic. The section and projection for `Q` restrict to a section and
projection between the real parabolic pair and the inverse image. Their Lie
maps compose to the identity on the real parabolic. Both maps and the
inclusion into `Q.parabolicPair` are geometric. For the section into `Q`
this follows by comparing tangent curves under the subgroup embedding.
For the inverse image it follows from the definition of the lifted tangent
relation and the geometric inclusion of the real parabolic.

The compact action preserves the inverse image by equivariance of the Levi
projection. Subtracting the section of the projection decomposes every
vector as a lifted vector plus a vector in the nilradical of `Q`, both for
`Q.lie` and for `mixedLie`.
