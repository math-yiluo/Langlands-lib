# Highest weights for a compact transfer

`VoganCompactType.weightSupport` is the set of complex linear forms on a compact Lie subalgebra that occur on nonzero joint eigenvectors. This auxiliary construction gives existence of highest weights in the sense of `VoganCompactType.HasHighestWeight` on both sides of a compact transfer.

For a nilpotent complex subalgebra, Lie's theorem supplies a joint eigenvector. Each joint weight has nonzero generalized weight space, so finite dimensionality gives only finitely many weights. Choose a weight maximizing the real part of evaluation on the specified element. Applying a positive root vector to the corresponding eigenvector gives zero, since a nonzero result would have weight increased by that root, contradicting maximality.

The ambient Cartan is nilpotent by definition. On the Levi side the given Cartan comes from a real compact Cartan. The trace form from left multiplication on the real algebra is negative definite there, by the dagger positivity identity. Its kernel vanishes, so the nilpotent real algebra is abelian by the trace form criterion. The equality of images under the inclusion identifies its abelian complexification with the transfer's Levi Cartan. This gives the nilpotence needed for the same highest weight argument.
