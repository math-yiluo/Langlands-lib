# Enveloping derivatives of compact Schwartz tests

`RealReductiveGroup.mem_zero_test` and `RealReductiveGroup.exists_central_test_bounds`
work on the norm-one group of a real reductive group of inner type. The former
regards a compactly supported Schwartz function as a smooth manifold test. The
latter gives a common bound for a finite family of right regular enveloping
operators \(D_j\). For each nonnegative weight exponent \(s\), there are
\(C\ge 0\) and finitely many Schwartz seminorm indices \(i_k\) such that
for every compactly supported Schwartz function \(f\), the functions
\(g_j=D_j f\) are again compactly supported Schwartz functions and
\[
  p_{[],[],s}(g_j)\le C\sum_k p_{i_k}(f).
\]

This is the estimate on the transformed tests used with the central operator
identity in N. R. Wallach, *Real Reductive Groups I* (1988), §7.4.6 (1),
printed p. 247. In §7.A.4.2, printed pp. 278–280, the operator algebra acts
continuously and the argument on p. 280 applies seminorms to finitely many
transformed vectors. The estimate here gives an explicit form of that step on
compact tests. Centrality is needed for the radial identity, while the estimate
itself holds for arbitrary enveloping elements.

Smoothness in the exponential coordinates is equivalent to manifold smoothness
by `contMDiffAt_iff_contDiffAt_mul_exp`. For the reverse inclusion of manifold
tests in Schwartz space, `zeroTestSchwartz` uses `SliceSchwartzTest`. Each mixed
derivative is continuous with compact support, so its weighted supremum is finite.

For one operator the proof allows an arbitrary extra left-invariant derivative
word \(w\) on the output. Lift the operator along `chartEnvelopingHom_surjective`
and use `complexEnvelopingRealLeftInduction`. The identity requires just the
input seminorm with word \(w\). Left multiplication by a real generator \(X\)
appends \(X\) to \(w\), since the generator differentiates along
\(g\exp(tX)\) and `mixedInvariantDerivative` folds the letters from the right.
Scalar multiplication scales the bound by the modulus. Addition uses the
triangle inequality, concatenates the lists of input seminorms and takes the
larger constant. Finally sum these estimates for the family with \(w=[]\).
Nonnegativity bounds each summand by that sum.
