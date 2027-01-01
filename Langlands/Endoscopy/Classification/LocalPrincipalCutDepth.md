# Deep levels for a block scalar

This module supplies the level and contraction arguments for `CutRayStatement`.
If the valuations of the block entries increase strictly in the order of the
blocks, every upper block ratio has valuation less than one. Its powers
therefore tend to zero. At every positive principal level the scalar gives
the Iwahori contraction of `Jacquet.diagonalUnits_isIwahoriContraction`.
For rank zero each element is the identity, so all the contraction conditions
hold directly.

For a closed embedding of a local group onto the block Levi, the preimages of
principal levels shrink to the identity and are compact. The open kernel of
the weight makes it locally constant by translation. Eventually the level
preimage lies in that kernel and in a common group of left and right
invariance of the test function. These observations give `eventually_deep`.

The last lemma transports the matrix factorization through a topological
group isomorphism, retaining the factor order and the depth. Together with
the stated stability hypotheses this gives `Descent.BlockLevels` and
compactness of the ambient level.
