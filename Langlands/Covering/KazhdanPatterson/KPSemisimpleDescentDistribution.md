# Invariant distributions on the lifted semisimple slice

`CoverSemisimpleDescentDistributionStatement` describes the distribution obtained by pulling a conjugation-invariant distribution back along a lifted semisimple conjugation map. The input is a test pushforward for the product of two-sided Haar measure on the cover and a fixed-unit invariant measure restricted to the slice. The pullback factors as Haar integration on the cover tensored with a slice distribution.

Left translation in the cover coordinate intertwines descent with inner conjugation on the target. Invariance on the target gives left invariance in the first factor, so `Distribution.haarTensorFactorization` gives the tensor decomposition.

A fixed unit in the kernel of the commutator character has a lift commuting with the semisimple lift. Right translation by its inverse, paired with conjugation on the slice, leaves the descent map unchanged and preserves the product measure. `Distribution.pushforward_eq_of_haarTensor_symmetry` gives invariance of the slice distribution under that fixed unit.

This is the distribution factorization and centralizer symmetry in semisimple descent for a covering group. [Wen-Wei Li, *La formule des traces pour les revêtements de groupes réductifs connexes II. Analyse harmonique locale*, §4.2](https://archive.numdam.org/articles/10.24033/asens.2178/)
