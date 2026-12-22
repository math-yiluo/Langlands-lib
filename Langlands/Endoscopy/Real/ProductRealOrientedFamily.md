# Discrete occurrences for an oriented section

`Frame.OrientedFamily μ φ π` asks for an exponent in `OrientedSpectrum φ`
whose genuine character in the frame's positive system occurs discretely in
$\pi$ with trivial split character. This refines `Frame.SpectralFamily` by
using the special orthogonal conjugacy class of the section. It is an
internal construction from the cocycle factorization and the compact Cartan
occurrence relation.

Suppose $\phi$ matches the orthogonal projection of discrete product data
$x$. Forgetting the orientation gives membership in the spectral family of
$x$. For an outer-stable section the two families coincide, by
`OrientedSpectrum.iff_signed`. For a compact Cartan of a group with
connected real points, a positive system and independent frame forms,
`realize_oriented` realizes **each** oriented exponent for Haar measure.
Indeed its signed spectrum gives a placement with equal genuine character,
and `standardCoroots` supplies the coroot calculation used by
`realize_position`. Existence of an oriented exponent then gives
`orientedFamily_nonempty`.

For a positive system $Q$, `ellipticParameter_iff_oriented` characterizes
an elliptic parameter by equality of a real Weyl translate with the genuine
character `ellipticCharacter` attached to an oriented exponent. In one
direction `factors_iff_oriented` supplies the cohomologous weight cocycle,
which has the same ordinary character. Conversely the oriented exponent
provides the factorization, and transport by the inverse Weyl element
recovers genuineness of the original character. Under independence of the
frame forms, `ellipticCharacter_inj` gives uniqueness of the exponent at
the chosen translate. This imposes no transitivity requirement on the real
Weyl action on signed placements.

`occurs_translate` starts with a discrete series modulo the split component,
its regular character function, and a strongly regular quotient formula
with nonzero scalar for the descended genuine character. It takes a signed
exponent giving a specified real Weyl translate. By `torusBase_position`
the ordinary character on the torus pulls back to the base of a placement.
Lifting each Cartan element to the cover and cancelling the cover coordinate
identifies the descent of the translate with this base adapted to $Q$.
`StrongFormula.weyl` and `StrongFormula.of_adapt` transport the formula back
to the frame system with nonzero scalar. Regularity of the placement and
`StrongFormula.occurs` now give occurrence at that very exponent. Applying
this argument to the oriented characterization gives
`EllipticParameter.oriented_occurs` without assuming outer stability.
The formula is an analytic hypothesis here. Identifying the family with an
entire Langlands packet would require additional results.
