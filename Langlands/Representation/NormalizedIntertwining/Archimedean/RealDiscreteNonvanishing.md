# Strict-cone nonvanishing for real discrete series

`exists_real_inversionWeightMultipliers` uses exponents `d_i = -2ℓi`.
Each real inversion gap increases by at least `2ℓ`, because its column
index is strictly greater than its row index. The old real gap is bounded
below by minus twice the sum of the absolute real parts of the exponents.
A sufficiently large natural number `ℓ` thus shifts every inversion gap
past the prescribed bound. `InversionFlagMinors` realizes this change
of exponents by smooth parabolic-invariant compact-finite functions.

`realDiscreteStrictNonvanishing` applies the shifted-integral criterion to
families of irreducible admissible real discrete-series blocks. The unitary
singleton Langlands parameter is tempered, so comparison of tempered
parameters gives a nonzero normalizing denominator in the strict cone.
The real discrete induction theorem provides a nonzero compact-finite
input at every twist. Together with the entire epsilon factors these are
the hypotheses needed to prove nonvanishing of every regular normalized
value in that cone.

This proves the strict nonvanishing implication of the closed-cone property
in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.1 (2), when the
blocks are discrete series and a regular value is given. [Article](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0.pdf#page=4)
