# The exponential comparison on a split torus

`rationalCharacterLaws` proves `RationalCharacterLaws`, the scalar
calculation for Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.8, pp. 208–209, and the comparison of
singularities in II.1.9(4), pp. 210–211.

The chart for $\exp-1$ contains zero in its source and target.
As $t\to 1$, its inverse at each $t_i-1$ therefore tends to zero.
So does every fixed linear combination $x$ of those coordinates,
and $\exp x$ tends to one. Apply the exponential addition formula
inside its ball of convergence to get multiplicativity in the character
variable. `exp_sum_near` iterates that argument for finite sums of
functions tending to zero. For integer coefficients `exp_int_near`
uses the natural power identity, applying it to the negative argument
for negative exponents. The right inverse property of the chart then
identifies the product with `LogGerm.eval`.

`exp_dist_near` applies `smallExponentialSubalgebra` to the whole
field. On the resulting closed ball the isometry $\exp-1$ preserves
the distance between $x$ and $-x$. Since $\exp(-x)=(\exp x)^{-1}$
there, this gives

$$
\|\exp x-(\exp x)^{-1}\|=\|2x\|.
$$

`equal_abs_of_equal_norm` uses `localNormedField_le` in both directions
to obtain equality of valuations. Applying the value group isomorphism
onto $\mathbb Z^{\times}_0$ gives equality of the normalized
multiplicative valuations, and `residueNormalizedAbsoluteValue` is
obtained from that valuation by `WithZeroMulInt.toNNReal` with base the
residue cardinality, so the residue-normalized absolute values agree. Finally substitute
the logarithmic pairings for $\chi$ and $q\chi$, use linearity and
factor out $|q|_F$. This also covers $q=0$ and the vanishing sets of
the root bases.
