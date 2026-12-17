# Matching centrally averaged factors at infinity

`KPTraceCoverData.archMatchedFactors` proves `ArchMatchedFactorsStatement`.
Take trace cover data of positive rank over a totally complex number field
and local Haar measures on the ordinary and covered centres. There is a
positive rescaling at each infinite place, depending only on these data.
For every pair of characters satisfying `IsKPCompatibleCentralCharacter`
with the linear character trivial on the positive split factor, use the
local restrictions `kpTraceLinearRestriction` and `kpTraceCoverRestriction`.
For any pair of tensors with `HasArchPowerFactors` at successor index,
apply `archScale` to the covering tensor. This leaves every finite factor
unchanged. The resulting local tests satisfy the following properties.

* Their central averages satisfy `kpTraceInfiniteMatch`.
* At each infinite place the pair satisfies `LocalTest` and the covering
  test satisfies `kpTraceInputAt`.
* The linear tensor satisfies `kpTraceLinearArchSmooth`, and the covering
  tensor satisfies `kpTraceArchConvolution` for any family of local Haar
  measures on the covers.

The proof applies the local result `archPowerCentre` with the global
character restrictions. To verify the character identity, first express
the normalized Bruhat scalar lift as a corrected power using
`scalarPowerLift_eq_corrected_pow`. At a complex place the pairing is
trivial, so the correction disappears. In split coordinates the $n$-th
power kills the coefficient and leaves the scalar $a^n I$. This proves
`archCentrePower_embedding`. The restriction formulas for the two
characters now give the local compatibility, with triviality on the
positive split factor removing the norm normalization on the linear side.
The trivial-sign criterion in `KPTraceStarOrbitComparison` assembles
these local matches. Smooth slices are multiplied by the same scalar as
the covering test. The convolution factors from `KPArchPowerFactors`
remain unchanged, with the convolution constant divided by the rescaling.
