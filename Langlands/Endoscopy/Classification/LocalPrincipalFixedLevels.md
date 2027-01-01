# Fixed points and principal level factors

For a descent satisfying `Descent.FixedBlocks`, this module transfers the
factorization and contraction conditions for block matrices to the embedded
group.

Write a fixed matrix as a product of an opposite unipotent, a block diagonal
and an upper unipotent matrix. Applying the endomorphism gives another such
factorization of the same matrix. The injectivity of `iwahoriProduct` with
ambient subgroup equal to the full group shows that all three factors are
fixed. This argument needs no stability of the principal congruence subgroup
under the endomorphism.

In positive rank the strict valuation inequalities give the matrix
contraction by `Jacquet.diagonalUnits_isIwahoriContraction`. In rank zero the
ambient group is trivial. Once the level lies inside the neighborhood in
`FixedBlocks.near`, each of the three fixed factors belongs to the image of
the embedding. Lifting the factors and using injectivity yields
`Descent.BlockLevels` for every sufficiently high level.

The three conjugation conditions and exhaustion pull back along the
embedding. For uniform contraction of the opposite radical, any open
subgroup in the embedded group contains the preimage of some principal
level. Apply uniform matrix contraction with this level as the target.
