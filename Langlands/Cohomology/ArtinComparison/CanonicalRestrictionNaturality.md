# Naturality on sections for the canonical Artin comparison

For an étale object \(U\to X\) of a complex scheme locally of finite type
over \(\mathbf C\), `sectionsRestrictToEtaleObject` is pullback of ordinary
global sections along \(U(\mathbf C)\to X(\mathbf C)\). The target uses the
local-homeomorphism restriction of the sheaf, identified with ordinary
inverse image by `TopCat.LocalHomeomorphOver.restrictionIsoOrdinary`.

`directImageSectionsIso_restriction` identifies étale restriction on
sections of the classical direct image with this pullback. Both maps
restrict the same presheaf of modules along a morphism to the terminal
local homeomorphism. The proof uses the evaluation formulas for the
section isomorphisms and the triangle identities of the equivalences
between sheaves on opens and sheaves on local homeomorphisms. The two
resulting morphisms agree by terminality.

`sectionsComparison_restriction` gives the resulting square for the
canonical Artin map on sections of any étale module sheaf. It uses
naturality of the pullback on sections and the unit formula
`inverseImageRestrictionIso_unit` to compare the two paths. The
coefficient identification on the target is precisely
`inverseImageRestrictionIso`.
