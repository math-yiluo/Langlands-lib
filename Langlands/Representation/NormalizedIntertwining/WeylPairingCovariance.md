# Covariance of the pairing in Weyl coordinates

`weylPairing` evaluates the section at the permuted parameter \(-\bar s\) at \(wx\), where \(w\) is the Tits representative of the block permutation. It pairs that value in the conjugate-linear slot with the reindexed value at \(x\) of the section at \(s\).

`inducedEval_unipotent_mul` and `inducedEval_levi_mul` restrict the covariance of normalized induction to the unipotent radical and the Levi. The former uses the trivial Levi projection and half-modulus on the radical. The latter uses the section of the Levi projection and the half-modulus on the product Levi. The open right stabilizer of each induced section fixes its entire evaluation function.

For invariant positive forms on the blocks, `leviTensor_pairing_neg_star` proves invariance of the tensor product pairing under simultaneous Levi action with parameters \(-\bar s\) and \(s\). On pure tensors, conjugating the first determinant twist makes it the inverse of the second, and blockwise invariance removes the untwisted actions. Tensor induction extends the equality in both slots. `leviTensor_reindex` transports the twisted tensor action through permutation of the blocks.

Conjugation by the Weyl representative sends the common radical into the two standard parabolics' radicals in their respective coordinates. Both evaluations are therefore invariant under left translation by a common radical point. On the common Levi, reindexing aligns the tensor actions so they cancel in the product form. The half-moduli are real and their product is `weylPairingCoefficient`. Intersecting the two open right stabilizers gives one for the pairing.

These are consequences of normalized induction as defined in `Basic`, the tensor product of the block actions, and the conjugation identities in `WeylRepresentativeGeometry` and `WeylRadicalMeasures`.
