# Haar measure in flattened Levi coordinates

For a refinement `S : BlockRefinement B` over a nonarchimedean local field, `flattenedLeviChamberHaar` proves `FlattenedLeviChamberHaarStatement`. The coordinate equivalence `flattenedLeviProductEquivContinuous F B S` sends the volume-one Haar measure on `(B.flatten S).Levi F` to the product of the volume-one Haar measures on `(S i).Levi F`.

The equality follows from the volume normalization on the integral Levi subgroups. The two successive Levi embeddings agree with the flattened embedding. Applying `leviEmbedding_mem_integralGL_iff` to these embeddings identifies the image of the flattened integral subgroup with the product of the inner integral subgroups. The product Haar measure gives that subgroup mass one. Its pushforward by the inverse equivalence is Haar and hence agrees with the flattened measure by `haarMeasure_eq_iff`. Composing the pushforwards gives the stated measure preservation.
