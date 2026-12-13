# Character bounds on positive translates of chamber representatives

`kpPositiveTranslate` multiplies a covered Levi element by `kpPositiveBlockLift`. Its projection scales each block by the covering degree power of the corresponding scalar.

Fix a genuine irreducible square-integrable representation, a block shape and a compact set of base group elements. Suppose the ambient character has the prescribed local values on the regular semisimple locus and satisfies a Weyl discriminant bound on every compact set of the cover. `kpChamberCharacterBound` bounds the Weyl factor times the character norm at every positive translate of each covered Levi element lying over the given compact set and admitting a regular slope chamber diagonalization over a closed, valuation-compatible extension of local fields. The bound is uniform in the element, the translate and the diagonalizing extension.

By `IsRegularSlopeChamber.translate_of_monotone` all these translates are regular with the same diagonalizer. For any finite collection, `hasSimultaneousIwahoriBasis_of_conj_diagonal` and `kpHasSimultaneousIwahoriBasis` give a common contraction basis. Apply `hasFiniteLeviCharacterBound_of_trace` to the normalized Jacquet trace estimate `hasFiniteCentralTraceBound_kpNormalizedJacquet`. Use the product of the within-block Weyl factors as common scalar. Its invariance under block scaling and `norm_kpBlockDiscriminantFactor_mul_inverseHalfModulus` identify the controlled norms with the desired weights.

The projection is proper. The inverse image of the compact set, translated by the finitely many central lifts in the estimate, has compact union. The assumed compact bound on that union thus suffices for every sample.
