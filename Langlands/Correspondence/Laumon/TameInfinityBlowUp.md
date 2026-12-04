# Geometry of the tame infinity blow-up chart

This module studies the map `tameInfinityBlowUpMap`, `(t, t') ↦ (tt', t')`, between two copies
of the affine line over the arithmetic target trait at `∞'`. This is the affine chart of the
blow-up used in Laumon 1987, (2.5.3.1)–(2.5.3.2), printed pp. 165–167. In each copy the line
coordinate is `t`, and `t'` is the uniformizer `tameInfinityUniformizerSection` of the trait.
The map multiplies the line coordinate by `t'`.

The map lies over the trait (`tameInfinityBlowUpMap_over`, and `tameInfinityBlowUpGenericMap_over`
for the arithmetic generic fibre). The uniformizer is nonzero, so it is a unit on the generic
point (`isUnit_tameInfinityUniformizerSection_on_generic`). Scaling by a unit has an inverse,
scaling by the inverse unit, so the arithmetic generic map is an isomorphism
(`isIso_tameInfinityBlowUpGenericMap`). Both charts are separated and of finite type over the
affine trait, so Nagata's theorem gives the compactification
`tameInfinityBlowUpCompactification`.

Pasting base-change squares compares the map on strict and geometric generic fibres with the
arithmetic generic map. The strict generic map is a base change of the arithmetic generic
isomorphism and is therefore proper (`isProper_tameInfinityBlowUpStrictGenericMap`). The
geometric generic fibre is the base change of the arithmetic generic chart along the spectrum of
a separable closure of the generic field. A separable algebraic extension is ind-étale, so the
geometric generic fibre is weakly étale over the arithmetic generic chart
(`weaklyEtale_tameInfinityGenericNearbyModel_input`). The geometric generic square of the map is
Cartesian (`isPullback_tameInfinityBlowUpGeometricGenericMap`). The general identity
`traitNearbyModel_i_comp` writes the special-fibre inclusion of a strict chart, composed with a
map out of the chart, as the first projection of the special fibre.

On the strict special fibre, `tameInfinityStrictPoint` is the origin. It is a section of the
special-fibre projection (`tameInfinityStrictPoint_comp_structure`). Over the residue field it
lies above the arithmetic origin (`tameInfinityStrictPoint_comp_chart`), and the strict special
chart is the base change of the arithmetic chart to the strict residue point
(`isPullback_tameInfinitySpecialChart`). The origin is closed
(`isClosed_tameInfinityStrictPoint`) because its section is a closed immersion. The special
map sends it to the target origin (`tameInfinityStrictPoint_comp_specialMap`), since scaling the
zero coordinate gives zero.
