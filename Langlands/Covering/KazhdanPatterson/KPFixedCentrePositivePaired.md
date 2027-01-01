# Positive single sums and three double exceptions

`HasKPPositivePairedTrace` strengthens `HasKPPairedTrace` by requiring a
positive real common multiplier in `HasKPPairedScalar`. Thus the two
restricted single sums are $cp$ and $cq$ with $c>0$, and the double sum
on pairs of restricted tests is $-cpq$. This is an internal consequence
of paired cancellation and an extra sign condition on one sum.

* `of_scale` compares the first single sum on one detecting test with the
  formula from `HasKPPairedTrace.common_scalar`. Cancellation of the
  nonzero target value identifies the two multipliers. `rational_scalar`
  uses the same uniqueness argument for the rational multiplier supplied
  by `HasKPPairedTrace.rational_scalar` under its integral span hypothesis.
* `singles` divides each single sum by the target value and takes real
  parts. The result has positive sum, so some term has positive real part.
* `three_doubles` assumes separation for both families of distributions.
  Write the signs of the real parts of the two ratios in the order of
  $p,q$. Starting with a positive single at the second place, apply
  `HasKPMixedCancellation.negative_in_class` at the first. The opposite
  distribution stays fixed, giving a double with signs $(-,+)$. Reversing
  the roles and using a positive single at the first place gives $(+,-)$.
  Finally keep the first distribution of the $(-,+)$ double. Its positive
  second coordinate forces a double with signs $(-,-)$. These three
  indices are necessarily distinct. The argument works for every pair of
  supported detecting tests and requires no integrality.

The signs concern real parts of ratios of complex trace values. They do
not assert reality of the traces or exclude such cancellations by themselves.
