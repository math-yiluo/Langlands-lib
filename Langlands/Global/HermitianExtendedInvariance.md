# Invariance and nonvanishing at individual rational levels

`adelicPlaneFiber` is the product of `realPlaneMeasure` and the finite
measure at a single rational level. For a normalized family on an extended
Hermitian space, the product is nonzero, finite on compact sets and
preserved by every adelic isometry. This includes the zero level. The
combined result assumes Haar measures for the chart, a nonempty diagonal
block with symmetric unit coefficients, a simple rational algebra with all
nonzero elements invertible and an involution of the second kind.

The nonvanishing proof adapts `HermitianNonzeroFiber`. With the last
variable separated in `lastPlaneVariableTuple`, its translation changes
the level by `finitePlaneLinear`. For almost every middle coordinate this
linear map has a continuous section by `ae_finitePlaneLinear_section`.
Thus `hasPositiveBoxBound_of_translations` supplies a local positive lower
bound at every finite tuple, independently of the size of the diagonal
block. Continuity of the disintegration gives `IsNormalizedPlaneFamily.ne_zero`.
The real measure is a pushforward of a nonzero product, giving
`IsNormalizedPlaneFamily.adelic_ne_zero`.

For invariance, `planeLevelRow_action` and `measurePreserving_adelicPlaneAction`
show each kernel integral is invariant. By `measurePreserving_of_testLimit`
this also holds for the limiting measure. The sum with weight one is
finite on compact sets because all continuous compact tests are integrable
by `IsNormalizedPlaneFamily.kernelLimit`. Restricting to a prescribed
finite value singles out one summand by `finiteLevel_injective`. This
restriction preserves finiteness and invariance, proving `finite_fiber`
and `measurePreserving` for the normalized family. Finally `finite_real`
tests the product on a compact real set times a compact open subgroup of
positive finite fiber measure.
