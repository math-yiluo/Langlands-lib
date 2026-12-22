# Restricted products in full centralizers

Arthur, *A stable trace formula I. General expansions and asymptotics*,
§4, pp. 51–53, uses a local product condition for global K-groups. In the
case of the identity quotient in *A stable trace formula II. Global
descent formulas*, §2, (2.8), one can obtain this condition for a
connected full centralizer from the ambient group. The argument below
concerns the induced subgroups for the identity conjugator.

Let $f:C\to D$ between components over a number field represent the full
centralizer of $x\in D(F)$. Given component localizations at every place,
`SingleComponent.localMap` is the homomorphism on local points induced
by the transported base change of $f$. It is compatible with evaluation
of an adelic point by naturality of the coefficient comparison. Evaluation
of the constant section attached to $x$ is the localized rational point.

`centralizer_image` proves that a family in the local groups of $C$ comes
from an adelic point exactly when its image in $D$ does. For the reverse
implication, the ambient adelic point commutes with the constant section
at every place by the localized centralizer property. Joint injectivity
of the projections gives commutation on the adelic test scheme. The
representing property lifts the point to $C$, and monicity at every
place identifies the projections of the lift with the original family.

`centralizer_restricted` applies this equivalence to the ambient
restricted product criterion, pulling back each finite-place subgroup.
For compact openness, the map representing a point centralizer is a
closed immersion by uniqueness of the representing object. In the
Hausdorff point topology it induces a closed embedding, so the preimage
of a compact open subgroup is compact open (`Component.centralizer_compactOpen`).
