# Finite Dieudonné theory over perfect fields

`Langlands.finiteDieudonne` proves `Langlands.FiniteDieudonneStatement`. For every prime and every perfect field of that characteristic, `primitiveAffinePointReconstruction` gives affine point reconstruction by primitive Witt covectors. Applying `FiniteDieudonneModule.realization` to these proofs gives a single family of exact contravariant realizations.

The relative Frobenius and duality results for this construction give the first two comparisons. Its base change theorem uses reconstruction over both fields and identifies scalar extension with the very same construction on the extended group. The first coefficient comparison and the affine identity cotangent theorem give both cotangent requirements. The order and étaleness conditions are part of the realization itself.
