# Restricted linear tests and their cuspidal operators

`kpLinearRestrictedTest V g f` uses a smooth compact kernel $g$ on the
archimedean matrix group, a Schwartz–Bruhat test $f_v$ at each finite
place in $V$, and the indicator of the integral subgroup elsewhere.
`kpLinearRestrictedAction` integrates this test against the canonical
full adelic action with adelic Haar measure.

The plot-smooth comparison `plotSmoothGeneralLinearEquiv` transports the
kernel to the group scheme. Uniform integrality of `glIntegralFamily`
and almost-everywhere integrality of adelic matrices allow
`isAdelicTestFunction_restrictedProduct` to prove regularity. Continuity
and compact support give integrability. The cuspidal compression is trace
class by `kpCanonicalCuspidalCompression_traceClass`.

Left multiplication by a matrix integral and invertible over the integers
at one place outside $V$ preserves the subgroup cut out by all the omitted
indicators. Its projections onto the infinite group and each displayed
factor are the identity. Thus the test is left invariant under this
insertion. Applying `kpCanonicalIntegratedAction_fixed` and the local chart
identification of the integral subgroup proves that the spherical subgroup
fixes every vector in the image of the ambient action.
