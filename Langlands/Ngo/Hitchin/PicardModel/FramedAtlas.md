# Family atlases by forgetting a framing

Ngô’s rigidification of the Picard stack at infinity (§4.5.6 and
Proposition 4.5.7, pp. 62–63) suggests a chart on the unframed
category of bundles. The argument here works for torsors obtained
from a group scheme by restriction along a family of tests, including the
families used in §§4.10 and 5.5.

`Framing.FamilyMarks` specifies a scheme over each member of the family, together
with a commuting square for each change of test. A `Classifier` consists
of a universal framed torsor on a scheme and a natural classifying map
which detects framed isomorphism classes. A `FrameCover` of a test torsor
is a smooth surjective change of test carrying a frame through which any
frame on a restriction factors.

`Framing.Classifier.atlas` uses the underlying unframed universal torsor
as its chart object. For each test torsor, use the frame cover as the
overlap scheme, and the classifying map of its framed pullback as the
arrow to the chart. For the lifting condition, an equality of pulled-back
classes gives an isomorphism. Transport the universal frame through it.
The resulting frame factors through the cover. The comparison between
iterated and direct pullbacks respects the transported frame by the
projection identities for torsors. The resulting framed isomorphism
forces the composite to the chart to equal the given arrow. This only
uses classification up to isomorphism and allows automorphisms.

For one marked section and a smooth affine group, `Framing.sectionCover`
pulls back the test torsor along the section. Smoothness of the torsor
follows by descent from the group using the torsor shear, and its
surjectivity is part of the torsor data. The universal property of the
pullback supplies the factorization of every frame.
`RigidifiedRepresentation.atlas` specializes this construction to the
parameter family of centralizers. `Framing.fixedAtlas` applies to a
fixed group on the original family with a chosen section, assuming a
classifier at that section.
