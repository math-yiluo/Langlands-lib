# Proof of the choice of inducing occurrence in a fixed family

`mixedSourceFamily` proves `MixedSourceFamilyStatement`, the choice of inducing occurrence with the negative embedding in case (4c) of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, pp. 132–135. The proof assembles `mixedSelectFamily` (the proof of `MixedSelectFamilyStatement`) and `mixedEmbeddingFamily` (the proof of `MixedEmbeddingFamilyStatement`).

`mixedSourceFamily` first restricts the packet hypotheses to degrees at most the smaller ambient degree. The strict inequality in `MixedKeys.Pair` allows the use of `PacketInput` there. Independence comes from `LocalIndependenceStatement`. The degree balance for the first presentation bounds its residual degree, and equality of the residual groups gives the same bound on the swapped side and for the diagonal key.

These packet facts allow `mixedSelectFamily` to choose an occurrence. Unpack its order data. By `mixedEmbeddingFamily` the projection for the negative word gives the required embedding. For any $j\geq 0$ the length $d+2(j+1)$ exceeds $d$ and has the same parity. The vanishing part of `mixedEmbeddingFamily` therefore contradicts the first-exponent test for a larger initial index. Together these two facts complete `MixedStandard.Packing`.

Use index zero in the one-block presentation. `JacquetRank.inducing` transports the trace of its GL block by the common catalog. The standard range preserves good type, and two groups in the family of a fixed group belong to the same family. Applying this observation at the ambient and residual groups gives the two family identifications. The resulting `MixedMember.Input` uses the prescribed dimension function, Weil representations and Arthur parameter by construction.
