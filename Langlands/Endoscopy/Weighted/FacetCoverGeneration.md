# Generation by the torus and reflection representatives

`CoverConstruction.System.generate` proves the generation clause for the data of `FacetCoverRootPairs`. Everything up to the final lift takes place in the split ambient group.

## One-sided containment

Over an infinite field, `IsSplitTorus.exists_factor_of_kpoints` extends containment on rational points to a factorization of the conjugated torus inclusion through the original closed inclusion. Consequently, on every test scheme the conjugated points commute with the original torus points. The torus is maximal split. Applying `IsMaximalSplitTorus.mem_normalizerPoints_of_commute_conjugate` shows that the conjugating element normalizes the torus. `chart_normalizes` transfers this argument through the chart's conjugation and the identification of the two test schemes for field points.

## The Weyl word

The two lower factors of `word` form an opposite factor pair for the middle positive root point. They give a normalizing representative, and `SplitPinning.oppositeFactorPair_weylAction` identifies its character action with the prescribed root reflection.

The Weyl image theorem identifies the image of the normalizer with the weight image of the root datum's Weyl group. Induction on this group produces a list of roots realizing any given action. A reflection gives a singleton, the identity gives the empty list and multiplication gives concatenation. This argument also applies when the root system is empty.

Multiply the normalizer point on the right by the inverse of this word. The result lies in the kernel of the Weyl action, hence in the centralizer. The maximal torus centralizer theorem places it in the torus itself. `System.rotation_image` compares each chosen lift with its ambient word. The preimage property `System.pre` therefore writes the remaining factor upstairs as the image of a tuple of units. Right multiplication by the lifted word gives the stated decomposition.
