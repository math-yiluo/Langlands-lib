# Haar-normalized cuspidal terms of a restricted linear test

`kpLinearRestrictedWeight V g f d t` is the cuspidal compression trace
weight of the restricted adelic test, multiplied by the reciprocal of the
common positive Haar scale in `kpLinearFactors_commonScale`. It uses the
same selection $d(S)=t$ for every outside Hecke test. The function $d$ is
arbitrary here.

The cuspidal compression is trace class and the ambient image has integral
level outside $V$ by `KPLinearRestrictedTest`. Thus `KPLinearTraceWeight`
gives absolute summability and `KPLinearSupport` at each nonzero term.
The unitary parameters on the support imply summability also after
multiplication by a finite product of spherical Hecke evaluations.
`kpLinearRestrictedWeight_hasSum_spherical` multiplies the corresponding
operator sum by the common normalization and moves that scalar inside the
class sum.

For an attached spectral system with exceptional set contained in $V$,
`kpLinearRestrictedWeight_apply` gives zero off the selected fibre. On the
fibre it gives the product of the character distributions at $V$ times the
archimedean operator trace. Indeed `kpLinearCompression_hasSum` supplies
trace class on the summand, the attached system supplies the outside fixed
lines, and the normalization cancels the scale in `kpLinearFactors_trace`.
The finite tests here are on the linear group. This computation is
independent of any transfer to the cover.
