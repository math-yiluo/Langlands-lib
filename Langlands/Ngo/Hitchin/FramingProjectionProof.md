# Geometry of the projection forgetting a frame

`framingProjection` proves `FramingProjectionStatement`, the geometric
comparison used to account for framing in the rank formula of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§4.9 and 5.6.
It assumes the two representations and a comparison \(j:J\to K\)
invertible at the mark, with fppf locally constant families of sections
of \(K\).

`Framing.forget_hom` gives the map \(f\) on classes, and
`Framing.marking_hom` gives \(q:J_x\to\ker f\) by changing the
frame on the trivial torsor. Both maps admit fppf local lifts.
For a family in \(\ker q\), `Marks.section_of_kernel` supplies
a section of \(J\) with the given value at the mark. Compose with
\(j\) and pass to a cover on which the resulting section comes
from the ground field. Naturality of the mark and invertibility of
\(j_x\) show that the family in \(J_x\) is locally constant. On
a nonempty member of this cover the map to the ground field is
faithfully flat, so the constant point already belongs to \(\ker q\).
On an empty member the unit point suffices.

`Framing.projection_geometry` now proves affineness and smoothness
of fixed relative dimension for \(f\) and étaleness of \(q\).
`framingProjection_of_mem` applies this result when the mark lies in
an open of agreement. It factors the geometric point through the open
immersion and transports invertibility through the natural isomorphism
for successive base changes.
