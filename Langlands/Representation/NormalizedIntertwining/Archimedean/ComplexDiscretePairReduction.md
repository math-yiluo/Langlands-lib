# Reduction of the complex discrete pair to a singleton swap

Mœglin and Waldspurger reduce the discrete series case to character intertwiners in *Le spectre résiduel de GL(n)*, §I.4(ii), p. 612. Over \(\mathbb C\), the discrete inducing data already consist of characters.

`complex_discretePair_of_singletonSwap` assumes a meromorphic presentation of the complex adjacent singleton integral with the elementary reciprocal Gamma denominator. The dimension in the complex Langlands parameter condition makes both blocks singletons. The identity permutation uses the constant identity presentation. At the transposition, the unitary characters contribute no real shift to the argument of the regularizer. The discrete lattice condition and the parity of the angular characters give nonvanishing of the denominator. The scalar normalization then gives the complex assertion.

`complex_discretePairHolomorphy` supplies the presentation from the complex
adjacent integral. A nonzero compact-finite vector in each block is a scalar
multiple of its character, so the character itself lies in the block
space as required by the flat-section construction.
