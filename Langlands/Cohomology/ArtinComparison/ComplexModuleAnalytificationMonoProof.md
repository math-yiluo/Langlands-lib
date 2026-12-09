# Monomorphisms and flat complex analytification

`complexModuleAnalytification_preservesMono_of_flat` identifies analytification of modules
with pullback along `complexAnalytificationMap` and applies
`RingedSpaceModuleAdjunction.preservesMonomorphisms_modulePullback_of_isFlat`. The flat
pullback theorem uses exactness of the stalk functor and flatness of extension of scalars
along the stalk map.

`complexModuleAnalytificationPreservesMono_of_affineSpace` chooses an affine open through
each complex point. Its finitely generated coordinate algebra is the quotient of a
polynomial ring, giving a closed immersion into `complexAffineSpace`. Flatness descends
from the ambient affine space to the affine open by the analytic Nullstellensatz and
base change, then transfers to the original stalk by the open immersion.

`complexModuleAnalytificationPreservesMono_of_vanishingGerms` supplies
flatness on affine space from `complexAnalytification_isFlat_complexAffineSpace`.
That theorem derives the equational criterion for flatness from the same
analytic Nullstellensatz by expressing holomorphic relations among polynomials
as combinations of polynomial relations.

`complexModuleAnalytificationPreservesMono` applies this implication to
`closedImmersionVanishingGerms` from `ClosedImmersionVanishingGermsProof`.
It proves `ComplexModuleAnalytificationPreservesMonoStatement` for all modules on
reduced complex schemes locally of finite type.
