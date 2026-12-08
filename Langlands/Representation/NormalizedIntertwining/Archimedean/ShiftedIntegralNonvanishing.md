# Testing regular normalized values by shifted integrals

`HasInversionWeightMultipliers B σ d` says that on each right translate of the
inversion cell, the change-of-exponent weight for `d` is the restriction of a
smooth `K`-finite function invariant under the left block parabolic. The
multiplier can depend on the right translate.

`normalizedValue_ne_zero_of_inversionWeightMultipliers` assumes that at the point
in question the normalizing denominator is nonzero for every choice of block
parameters. It also assumes holomorphic epsilon factors, a smooth compact
Iwasawa factor, nonzero `K`-finite inputs at all twists, and inversion weight
multipliers for shifts beyond any prescribed convergence threshold. The shifts
have nonnegative real gaps on the inversions.

For each input at the shifted point and each argument `g`, the proof transports
the input to the original parameter and multiplies it by the multiplier for `g`.
Under flat transport these two inputs agree along the translated inversion cell.
Their convergent integral values therefore agree on the sufficiently positive
inversion cone. The cleared normalization identity and entire dependence of
individual numerator evaluations extend that identity to the original point.
If the regular normalized value were zero there, every convergent integral of
a shifted input would vanish. The convergent operator is nonzero by
`isIntertwiningIntegral_ne_zero`.

The determinant twists, self-dual Haar measure, and scalar normalization
`N = r⁻¹ M` follow Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989),
§I.1, pp. 606–607. The coordinate integral and agreement with it on a
convergence chamber are the hypotheses `IsIntertwiningIntegral` and
`IsUnnormalizedPresentation` in `Archimedean.Basic`. The shifted test is
derived by multiplying flat sections and applying the identity theorem to
their entire numerator evaluations. [Article](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0.pdf#page=3)
