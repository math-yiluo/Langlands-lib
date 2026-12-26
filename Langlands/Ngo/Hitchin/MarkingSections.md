# Evaluating global automorphisms at the mark

The ambiguity in the choice of frame for a fixed class in the Picard
comparison of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§4.9 and 5.6, comes from global sections of the group.

`familyMark` places the mark in the unframed family over each test.
It is natural in the test and agrees with the mark of the rigidified
presentation under `curveIso`. Given a section on the test curve,
`reassociateSection` projects it to the coefficient group and uses
the pullback property to recover a section in the unframed family.
`eval_section` compares its value at the mark with the original
frame by the two projections of the specialized group.

For a point in the kernel of the marking homomorphism, the trivial
bundle with that frame is isomorphic as a framed bundle to the one
with unit frame. Evaluating such an isomorphism at the unit section
gives a global section whose value is the specified frame.
`Marks.section_of_kernel` gives this conclusion for every test scheme.
