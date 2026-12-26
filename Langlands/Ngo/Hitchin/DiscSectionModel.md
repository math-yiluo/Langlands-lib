# The local factors in one integral frame

This is a groupoid calculation for the local factors and action in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§3.2–3.3 and §4.15.
It combines the frame of `DiscReferenceSection` with the comparisons of
`DiscGrassmannian` and `DiscSpringerEquivalence`.

Fix a map from a power series disc to the curve family and a section of the
reference torsor there. The test algebra may extend the coefficients of the
disc, with the induced map to the same curve family. The puncture must map
to the chosen open chart. `selfTest_comp` also allows one to take the test
algebra equal to the coefficient ring, since the coefficient map of power
series is then the identity.

Take the centralizer affine, flat and locally of finite presentation.
`sectionPicard` sends the groupoid of centralizer modifications with given
open object to the discrete category of Grassmannian points for the
restricted centralizer, using a section of the open object to give the frame.
For the Higgs comparison take the structure group affine, flat and locally
of finite presentation and the characteristic map affine. `sectionSpringer`
identifies the modification groupoid of the reference pair with the discrete
category of points of the twisted Springer fibre. The comparison of fields
uses `fibreAtSection`. Affineness of the characteristic map implies
separatedness of this space of fields by base change.

`sectionAction` is the Picard action on this fibre. It uses the homomorphism
of the restricted centralizer evaluated in the chosen frame. The fixed point
and extension laws are `hom_fixes` and `fixed_extends`. For a framed disc
operation satisfying `PunctureFormula`, `section_smul` proves equality of
the image of its output with the action on the images of its inputs. The
object maps of both equivalences are the framed classes, so this follows
from `Coordinates.Fields.springer_smul`. The equality concerns points of
these local functors at the specified test algebra.
