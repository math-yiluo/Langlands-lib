# Transporters and the fixed-level Harris CM comparison

For a transporter `b : V ⟶ U`, write `a` for its element after applying
`cmHarrisInverseOppositeLevel`. The map of translated ball covers sends
`(z, t, g)` to `(z, t, g a)`. The real frame `t` and ball coordinate `z`
are preserved. The intertwiner `cmHarrisFullLevelTensorTranslate` acts
by the same finite right translation on the smooth functions and by the
identity on the coefficient representation. The map
`cmHarrisFullFormSectionsPullback` pulls back global forms along the cover map.

The cochain comparison commutes with these two maps. To check the
square on a global form, the proof evaluates at a point of the cover
and writes the tangent vectors in the Harris ball frame. The formula
`cmHarrisFullCochainFormOnSlice_frame` then expresses the two sides as
twisted tensor evaluations. The equality follows from
`cmHarrisFullTwistedTensorEval_translate`, since the frame action commutes
with finite translation.

The theorem `cmHarrisFullCochainCohomologyEquiv_naturality` passes this
identity to cohomology. The proof takes a cocycle representative and
compares the two resulting cycles using the injective map from cycles
to cochains. Naturality of the projection from cycles to homology
gives the equality on classes.

This compatibility follows from the construction of invariant forms
by evaluation on tangent frames in Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second
edition, Chapter VII, §§2.2, 2.5 and 2.7. The finite-level maps use the
right action on the Harris CM tower described by Harris–Taylor in
*The Geometry and Cohomology of Some Simple Shimura Varieties*,
Chapter III, §1.
