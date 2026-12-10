# Maps to a Harris level from a pointed connected base

`representedCMPointedHomEquiv` identifies maps from a connected admissible
base to a represented Harris level with normalized polarized classes at
a chosen geometric point of the base. It composes representability with
`disconnectedClassTowerConnectedIso` and the unpointed evaluation
isomorphism. Its forward map evaluates `representedCMConnectedClass`
at the chosen point.

`representedCMPointedHomEquiv_map` applies the compatibility of level
transitions with representability and the naturality of the two comparison
isomorphisms in the level. `representedCMPointedHomEquiv_comp` uses
naturality in the base and `unpointedClassTowerPullback_evaluation`.
It computes precomposition by a morphism of bases as pointed pullback
from the image of the new base's geometric point.
