# Ordinary weights for a product comparison

`ProductLinearWeight` expresses the ordinary class weight of a cutoff tensor operator as a scalar times the product of the `modelWeight` distributions at the chosen finite places and the operator trace at infinity. The hypotheses prescribe the tame factors outside the chosen set, regularity, the finite tests with their scalings and the smooth kernel giving the product at infinity.

`productLinearWeight` derives this formula from `regularLinearWeight` under its Haar and positivity conditions. The cuspidal representation has the specified character and outside fixed vectors. At every chosen place except a distinguished one a twist realizes its local component. The reference central test `productReference` uses the zero function and trivial character to retain the given central measure and cutoff. The scalar is `kpTraceLinearDistributionScale` for this reference test divided by the product of the local transfer factors. Its nonvanishing follows from `regularLinearWeight`.

Identify the finite set with the option type on the complement of the distinguished place, sending `none` to that place. Choose the realized twists on the complement. The identity `prod_modelWeight` converts the product to the single distinguished distribution times the twisted distributions, so the formula from `regularLinearWeight` applies.
