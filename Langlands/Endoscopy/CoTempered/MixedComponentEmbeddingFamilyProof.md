# Maximality and the two mixed embeddings with component-tempered input

`mixedComponentEmbeddingFamily` proves `MixedComponentEmbeddingFamilyStatement`, derived from the Jacquet argument in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, p. 132.

Consider a length $e>d$ of the same parity as $d$. Above $t$ the block is absent, so apply the assumed vanishing. Up to $t$ it has multiplicity one, with its predecessor present. The correction in the comparison of generator values is the same and nonzero at the two lengths. Alternation therefore forces the two tempered generator values to be distinct, since each squares to one. The top derivative criterion implies that the full derivative vanishes. This is the first derivative since the multiplicity is one. The inverse Aubert permutation takes the initial tempered class back to the inducing class and transports this vanishing to the negative operator.

Finally `jacquetProjection` applies to each of the two selected words. The common multiplicity $(m-1)!$ is positive, so the projected quotient supplies the required map into each of the specified inductions.
