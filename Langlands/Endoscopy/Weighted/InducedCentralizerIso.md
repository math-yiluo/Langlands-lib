# Centralizer isomorphism at the inducing row

This construction implements the identification of tori used in the local
comparison in Halleck-Dubé, Lemma 16.20, pp. 158–159. Fix ordinary charts
$A$ for the original family and $H$ for the induced family with the same
toral parameter under restriction. The inducing row uses all of the roots
in the inducing subsystem $S$.

`RootInduction.centralizerIso` is an isomorphism $A.T\simeq H.T$ over the
local field. It is obtained by applying the absolute character functor's
inverse on morphisms to the equivariant equivalence `centralizerCharacters`
from `InducedCentralizerAction`. The lemma
`pullback_isoOfEquivariantAbsoluteEquiv` identifies the actual geometric
pullback by applying the two fully faithful functors to their preimages.

In the chart coordinates, `centralizerIso_character` gives the prescribed
restriction map on every character. By `centralizerIso_root`, the pullback
of each induced root is its indexed original root. By
`centralizerIso_coroot`, the isomorphism carries the corresponding original
coroot to the induced coroot. The latter equality follows by evaluating both
sides on every induced character, using the two chart pairings and the
pairing identity of `InducedDatum`. This calculation concerns the generic
fibre and makes no assertion about integral models.
