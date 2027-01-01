# Central lifts and chambers in an ordinary matrix subgroup

`Descent.ordinaryRay` proves `OrdinaryRayStatement` using the fixed point
factorization and contraction from `LocalPrincipalFixedLevels`.

The Levi inclusion is a closed embedding. Indeed, the chart product is a
closed embedding and the Levi is its restriction to the slice where the
radical coordinate is one. The block scalar belongs to the matrix image by
hypothesis and lies in the block Levi. Its lift therefore comes from the
Levi of the descent. Since the scalar commutes with all block diagonal
matrices, injectivity of both inclusions makes this lift central.

The matrix inclusion of the Levi is a topological embedding. Thus the
preimages of sufficiently deep principal levels lie both in the kernel
of the weight and in a compact open subgroup of left and right invariance
of the test. The weight is locally constant by translation. The preimages
in the group and the Levi are compact by closedness. These facts and the
contraction give the desired `Jacquet.DeepLevel`.

Apply `blockChamber` to powers of the central lift. The block ratios tend
to zero by `strict_block_ratios`, and the twist is trivial. For the given
test, left invariance ensures that any set covering its nonzero locus
contains each required coset. This yields the chamber and Jacobian
conclusions.

For uniform strictness on a compact set \(S\), let \(V\) be the level in the
Levi. The product \(VS\) is compact and open. Apply the same chamber theorem
to its characteristic function with cover \(VS\). This cover contains every
required coset since \(V\) is a subgroup. The `StrictAt` clause of `OnRay`
then applies at once to all of \(S\).
