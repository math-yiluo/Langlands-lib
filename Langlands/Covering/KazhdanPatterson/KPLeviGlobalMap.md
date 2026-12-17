# One global block map and the local inducing representations

Fix an adelic KP cover, an ordered block decomposition, and a genuine discrete summand on each covered block. Let $\xi$ act on an inner product space $R$ for the adelic covered Levi and let $Z$ be a subspace of $R$.

`KPTraceCoverData.HasGlobalBlockMap` asks for one continuous multilinear map on the block quotient $L^2$ spaces. On the prescribed summands its image lies in $Z$, it is nonzero there, and it intertwines simultaneous right translation by the covered idèle-power blocks with $\xi$ applied to their product. The target representation and the map are independent of the finite place.

`HasEquivariantBlockMap.restrict` retains the same multilinear map on restriction along compatible homomorphisms. For the restriction to a finite place, the compatibility of the product is `twistedLeviEmbedding_powerBlockHom`. On each factor `localPowerBlock_val` recovers the block action used for the lower-rank cover. Thus `HasGlobalBlockMap.atPlace` works for any compatible local comparison cochain. The explicit `twistedLeviMap` is obtained from `blsBlockMapData_of_finiteCoefficients` using the completion kernel characters and the skew law for the KP Hilbert symbol.

`HasLocalizedInduction` asks that the restriction of $\xi$ to the local covered Levi have an irreducible admissible genuine smooth model with dense images in $Z$ as in `HasUnitaryLocalModel`, and that normalized induction have a one-dimensional spherical space with the specified parameter. With the global map this gives `HasBlockInduction` by taking `twistedLeviMap` as comparison.

For more than one block of positive size, `KPLeviParameter.of_globalBlockMap` now applies `KPLeviParameter.of_blockInduction` when this local induction property holds almost everywhere for every generating uniformizer. It takes Mezo's Assumption 1, the compactness of the additive adèle quotient, compatible lower-rank cover data and bicontinuous completion identifications as hypotheses. This is a sufficient criterion. It assumes the global map and the local induction property.
