# Real tempered holomorphy from adjacent discrete-series swaps

`RealDiscreteAdjacentHolomorphy` is the adjacent-swap case of the holomorphy
claim for irreducible admissible real discrete-series blocks. It assumes
that the real part of the one inverted exponent difference is nonnegative.

`realDiscreteSeriesHolomorphy_of_adjacent` uses the real normalized cocycle
and existence of normalized meromorphic presentations. Each discrete block
is tempered by its singleton unitary parameter. Peeling off adjacent swaps
gives holomorphy for each permutation. The cocycle gives injectivity on equal
inversion gaps, and `realDiscreteStrictNonvanishing` supplies nonvanishing
in the strict cone. The longest-permutation reduction then gives
nonvanishing throughout the closed cone.

`realTemperedHolomorphyFor_of_discreteAdjacent` uses the real existence theorem
for normalized presentations given unnormalized ones. The zero-twist product
presentation and pointwise refinement carry the closed-cone conclusion from
real discrete-series blocks to all real tempered blocks. The combined
reduction `temperedHolomorphyStatement_of_realDiscreteAdjacent` uses the complex
tempered reduction for its complex component.

The adjacent and longest-permutation steps follow Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §I.1, pp. 607–609. The product and
refinement steps use the discrete-series parametrization and induction in
stages from §I.3 and §I.11. [Article](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0.pdf#page=5)
