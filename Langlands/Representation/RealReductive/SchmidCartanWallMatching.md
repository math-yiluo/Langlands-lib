# Extracting the matching coefficients from a Cartan wall

The definition `schmidCartanWallExpansion` is a finite sum of exponentials
of real-linear forms from the common wall to \(\mathbb C\). In the
comparison of two normalized Cartan expressions, the wall restriction can
identify distinct exponents.

The theorem `schmidCartanWallExpansion_fiber_sum_eq_of_eqOn` recovers the
coefficient sum at each restricted exponent from equality on any nonempty
open patch of the wall. Choose a direction outside the kernels of all
nonzero differences of the wall forms. Evaluations on that direction
have the same equality classes as the wall forms. Restrict the given
equality to a short line through a point of the patch. Independence of
exponentials in the line parameter recovers the grouped coefficients,
with a common nonzero exponential factor in each group.

When all wall forms are distinct, `linearIndependent_exp_wall` gives
linear independence on the patch. When a fiber consists of a Weyl index
and its distinct reflected partner, `schmidCartanWallExpansion_pair_sum_eq_of_eqOn`
compares the two sums of paired coefficients. This gives the extraction
in the proof of Harish-Chandra's Lemma 26 once the two boundary
expressions are equal and the wall fibers are identified.

The theorem `schmidSplitCartanExpansion_eq_numerator_of_wall` combines this
extraction with the polynomial growth argument. On each wall fiber the two
split rates are opposite and nonzero. Thus equal split rates have distinct
wall forms, giving the independence needed for the growth estimate. The Weyl
sign converts unsigned pair sums into the signed matching equation.

[Harish-Chandra, *Discrete Series for Semisimple Lie Groups I* (1965),
§13, Lemmas 26 and 27, pp. 270–271.](https://doi.org/10.1007/BF02391779)
