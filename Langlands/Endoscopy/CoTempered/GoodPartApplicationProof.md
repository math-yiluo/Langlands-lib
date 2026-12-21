# Proof of the application and the strict dimension bound

`GoodPartImage.strict` compares the two inducing degrees using the key identifications of the original and new marks. The new block list consists precisely of the good blocks. The original list also contains the discarded half and its conjugate dual. The [zero dimension criterion](GoodPartKeysProof.md) makes the dimension of a nonempty discarded half positive. Additivity of the sum of the block dimensions proves strict decrease.

`goodPartApplicationOf` first checks whether the original inducing key has empty discarded half. Otherwise take the specified removal models and use the L-representation clause of [complete reducibility](../Parameter/CompleteReducibilityStatement.md) over the marked field extension, together with [gamma multiplicativity](../Parameter/SumGamma.md), in [the transfer theorem](GoodPartReductionProof.md). In the ordinary case apply strict decrease and read the equation equivalence from the image. In the exceptional case retain the direct conclusion.

`goodPartApplication` supplies the two inputs using [the proof of gamma multiplicativity](../Parameter/SumGammaProof.md) and [the proof of complete reducibility](../Parameter/CompleteReducibilityProof.md).
