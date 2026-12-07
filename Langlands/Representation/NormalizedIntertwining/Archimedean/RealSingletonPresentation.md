# Presentation denominators for real singleton blocks

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.4(ii), reduces the real discrete-series swap to elementary intertwiners between characters. For the real character data in `HasRealSingletonCharacter`, the adjacent presentation uses the chart regularizer at the difference of the parameters shifted by the difference of the character exponents.

`realSingletonPresentation_of_composition` applies the singleton inversion-product induction with this regularizer. `realSingletonPresentation_of_blockSwap` evaluates the resulting denominator at the parameter that is constant across the singleton positions of each original block. The inversion product then ranges over the crossings of the two blocks. Its value depends only on the two lists of exponents up to permutation, so it equals `realPairChartDenominator` for the prescribed discrete supports. The length-additive composition law is a hypothesis of both results.
