# Ordinary tensors in local completion coordinates

`kpTraceCompletion v` is the inverse of `adicComparison v`. It converts the
completion used for local points of the group scheme to the completion used
for the finite local cocycle. Both maps are continuous. This is a choice of
coordinates derived from the two realizations of the adelic general linear
group in `KPNumberFieldAdelicComparison` and `KPLinearFactorTransport`.

`kpTraceCompletion.finite` identifies the local evaluation of the adelic
matrix with the completion chart applied to its scheme-theoretic local
component. The proof applies naturality of `affinePointsEquiv` to the
projection and compares entries. `kpTraceCompletion.integral` applies the
comparison of the integer rings to each entry of the matrix and its inverse.
At an infinite place `kpTraceCompletion.infinite` follows by evaluating the
entries after `infiniteHomeomorph_infinite`.

`kpTraceCompletion.tensor` identifies the pullback of `linearTensor` with
`kpLinearRestrictedTest` multiplied by the finite product of the local
scalars. The hypotheses prescribe a scalar times the displayed test at each
place in a finite set, a scalar times the integral subgroup indicator at each
other finite place, and the infinite product as a given smooth compact
kernel. All but finitely many scalars must equal one.

Almost all finite components are integral, so the family of values differs
from one at only finitely many places. The proof splits the product into
finite and infinite places. If a required integrality condition fails, its
factor vanishes. Otherwise, extracting the scalars leaves a product supported
on the displayed set. The coordinate identities turn these factors into
exactly the pullbacks used by `kpLinearCompletionTests`. This gives the test
equality required by `kpTraceLinearOperator.compression`.
