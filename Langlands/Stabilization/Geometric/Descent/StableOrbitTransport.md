# Transport of the global stable orbit

Arthur, *A stable trace formula II*, §2, pp. 25–26, compares the inner sums of (2.9) after a change of central extension. This module gives a sufficient condition on tests for the corresponding bijection of indices.

`BasisTransport.onUnipotents` restricts the partwise map on extended endoscopic labels. It uses preservation of the identity part and the characterization of stable labels by vanishing on stably null tests. The resulting map is injective on the whole stable unipotent set.

`StableOrbitTransport` takes an isomorphism of the rational points of the two component schemes. For each component it asks for one pair of realizations of its two localizations by automorphisms such that the test map carries pullbacks for the first to pullbacks for the second. These conditions concern the two local descendants and the diagonal maps. Existence of the realizations with this compatibility is an input.

`action` proves equivariance. Express a target test as the image of a source test and choose a representative supported in the required component modulo stably null tests. Its translate and its transported translate then evaluate corresponding unipotent forms equally. Injectivity of the realization of stable unipotent labels as linear forms identifies the translated labels. Surjectivity on components now gives equality of the orbit image with the target orbit.

`normalized` reindexes the finite sum by the restricted injection, assuming equality of the individual stable coefficients under the endoscopic basis map. Each distinct label occurs once, even for a nonfree action. The divisor uses the order of the full group of rational points of the component scheme, which the group isomorphism preserves. The argument applies to the chosen starting label and its image.
