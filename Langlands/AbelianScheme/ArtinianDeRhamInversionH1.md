# Inversion on first de Rham cohomology

Let the base be a local Artinian rational algebra and suppose the
finite affine cover has an involutive chart assignment for inversion.
Write an even degree-one de Rham cocycle as a pair of a function
cochain and a one-form cochain. Exactness of the even function complex
in degree one gives an even function primitive for the first component.
After subtracting its total boundary, the one-form is Čech compatible
and is still even under inversion.

The coordinates of a compatible one-form in a global invariant frame
are constant. Inversion negates each member of that frame. Consequently
the remaining even one-form vanishes, and the positive eigensummand
has zero first cohomology. The negative eigensummand therefore computes
all of first relative de Rham cohomology.

`oddDeRhamH1Iso_hom_apply` records that this isomorphism is the map induced
on cohomology by the inclusion of the negative eigensubcomplex.
