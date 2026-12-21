# Compact-finite tests and normalization on two components

This is the restriction argument for the parameter-dependent intertwining
operators of AGIKMS (arXiv:2410.13504v3, §1.7 and Appendix A.6).
`BothTested` requires the scalar property under consideration on each
output chart, evaluated by any continuous linear functional on the target
Hilbert induction, for inputs compact-finite on both charts. As in
`ArchimedeanTests`, all spaces for these tests are fixed smooth or Hilbert
fibers. In particular one can take meromorphy on the continuation domain or
analyticity at a regular point, including an imaginary twist.

`tested_lift` transfers any such test property from the connected operator
by the restriction formula in the fixed picture. For `tested_liftOuter`,
the input chart is reversed and precomposed by the reflection. This still
gives a compact-finite section. In fact the compact orbit of the pullback
is the linear image of the original compact orbit, since the reflection
permutes the elements of the maximal compact subgroup. This argument also
works with a fixed map on values if the resulting pullback is linear.

`lift_scalar` and `liftOuter_scalar` prove the full identity from a scalar
identity $rJ=sN$ of subgroup operators, by restricting to both charts.
`lift_normalization` transports the equation $J_t=r_tN_t$ on any filter
where it holds, for instance near a point with the point removed. The
same holds after precomposing with the reflection. One can interchange
$J$ and $N$ for an inverse normalizing factor. The factor is supplied by
the subgroup formula and remains unchanged. These statements assume the
operators being lifted preserve the image equations.
