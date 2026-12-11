# Reduction to real singleton swaps on the discrete-series lattice

`realCenteredSingletonLatticeReduction` derives the image equality and the two point holomorphy assertions of Mœglin–Waldspurger I.8 (ii) from `RealRankTwoLatticeSingletonReverseSwap`. This swap hypothesis concerns real pairs in the upper or lower singleton endpoint band. One segment is a singleton and the other is longer. At least one of the underlying discrete-series blocks has rank two and the pair is on the discrete-series lattice.

The proof supplies the other cases of the singleton swap. For real data off the lattice it applies `realCenteredPairOffLatticeSwap`. If both real segments are singletons, the endpoint band gives an absolute real difference less than one. The two fine orders are intertwined bijectively in this range. The quotients for the original and reflected data give the coarse surjection by Hermitian transposition and the reverse-induction kernel property. When both underlying real discrete-series blocks are rank one, the inverse of `centeredCharacterSegmentSwapIsomorphism` supplies the coarse swap. The endpoint band implies the nonseparation required by that result.

The singleton length induction and the opposite-quotient criterion then give the real endpoint irreducibility used in the point reduction. The complex point assertions come from `complexDiscreteSeriesSegmentDiagramAtPoint`.
