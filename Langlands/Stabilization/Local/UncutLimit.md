# Weak integration from compact height cuts

`UncutLimit.Statement` gives a sufficient condition for the operator
family used by `CutOperator` and `CutExpansion`. It is an auxiliary
argument for the height twists and almost compact tests of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, p. 1206 and X.7.2–X.7.3, pp. 1230–1233.

Let \(h\) have compact cuts \(b_X(H)h\), where each \(b_X\) is smooth
with compact support and \(b_X(X)=1\). In one adelic omega representation
\(\pi\), suppose each cut modulated by any height character
\(e^{-2\pi i\langle H,p\rangle}\) is a test whose twisted operator has
image in a fixed finite-dimensional subspace \(W\) of the core.
Assume integrability of
\[
 y\longmapsto h(y)\ell(\pi(y)\,\mathrm{twist}(x))
\]
for each core vector \(x\) and continuous linear functional \(\ell\)
on the representation space, with left Haar measure.

Then there exists a unique family satisfying `CutOperator.Uncut`.
At every frequency its image lies in the same \(W\).
The uniqueness holds among all families satisfying `Uncut`, independently
of the chosen finite-dimensional bound. The hypotheses concern the
given compact cuts and scalar integrability. They leave the verification
of the common image bound in a particular representation to the application.
