# Normalization of the common inversion line estimate

`IsNormalizedPresentationWith.inversionLineGrowth` gives right quotient growth
for the compact evaluation of the numerator divided by the presentation
denominator on a differentiable line $s(z)$ with $s_i(z)-s_j(z)=z$ on each
inversion. It applies to any input family with constant compact restriction.
It assumes `HasInversionLineGrowth` for the unnormalized presentation and
`HasPairFactorStripBounds` for the parameter system and character. The former
holds for irreducible admissible real and complex blocks by
`GeneralLinearResidualInversionLineTransfer`.

## Scalar estimates

`HasPairFactorStripBounds` bundles strip exponential growth of the reciprocal
pair $L$-functions, their nonvanishing in the right half-plane specified by
the exponents, and differentiability and strip exponential growth of pair
$\varepsilon$-factors. The real and complex instances use the strip estimates
of `GammaStripGrowth` and the right half-plane regularity theorems. The
explicit epsilon formulas show that the norm depends only on the real part,
so continuity bounds it on each closed strip by the bound on a real interval.

On the common inversion line, each argument of a reciprocal pair $L$-function
is $z$ or $1+z$. Translation and finite products therefore give the strip
estimates for the two entire normalizing functions. The exponent bound in
`normalizingNumerator_ne_zero_of_lt` makes the numerator nonzero far to the
right. This proves `HasPairFactorStripBounds.inverseFactor` for the inverse
normalizing factor.

## Cleared identity

Write $P_0$ for the unnormalized presentation and $P$ for the normalized one.
`IsNormalizedPresentationWith.cleared_eval` evaluates their defining identity
and cancels the unnormalized denominator and the normalizing numerator wherever
both are nonzero. The resulting product of the unnormalized flat evaluation
and the inverse normalizing factor has a strip quotient extension. Multiplying
by the denominator of $P$ gives the numerator evaluation on a right half-plane.
Both of these presentation functions are entire on the line, the latter by
`MeromorphicFamily.chart` and constancy of the input compact picture.
`HasStripQuotientExtension.growth` gives the claimed estimate even if the
restricted denominator of $P$ vanishes identically, in which case Lean's
quotient is zero.
