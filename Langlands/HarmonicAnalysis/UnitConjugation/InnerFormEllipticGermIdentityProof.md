# The value at zero from elliptic orbital germs on inner forms: proof

This module proves
`Langlands.HarmonicAnalysis.UnitConjugation.InnerFormEllipticGermIdentityStatement` of
`Langlands.HarmonicAnalysis.UnitConjugation.InnerFormEllipticGermIdentityStatement`, as the
theorem `Langlands.HarmonicAnalysis.UnitConjugation.innerFormEllipticGermIdentity`.

Let \(A\) be a split central simple algebra of degree \(n\) over a characteristic-zero
nonarchimedean local field \(F\), and \(B \simeq M_m(D)\) a central simple algebra of the same
degree. Take matching regular elliptic elements \(X = i_A(a)\) and \(Y = i_B(b)\) of a degree-\(n\)
field \(T\) embedded in both, measures as in the statement, and \(0 < |t| < 1\). If two
Schwartz–Bruhat tests \(f_A, f_B\) have equal orbital integrals at \(t^{2k}X\) and \(t^{2k}Y\) for
all sufficiently large \(k\), then \(f_A(0) = (-1)^{n-m} f_B(0)\). This is the identity germ
comparison of Rogawski, *Representations of GL(n) and division algebras over a p-adic field*,
Duke Math. J. 50 (1983), Theorem 2.2 (printed p. 171) and §3 (printed pp. 175–177), in the form
used by Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter I, Lemma 3.7 (printed p. 27); the statement's page gives the full
description.

## Proof

The theorem `innerFormEllipticGermIdentityReduction` of
`Langlands.HarmonicAnalysis.UnitConjugation.InnerFormEllipticGermIdentityReduction` proves
`InnerFormEllipticGermIdentityReductionStatement`, the implication

`LieAlgebraEulerPoincareFunctionStatement → InnerFormEllipticGermIdentityStatement`.

The theorem `lieAlgebraEulerPoincareFunction` of
`Langlands.HarmonicAnalysis.EulerPoincare.LieAlgebraFunctionProof` proves
`LieAlgebraEulerPoincareFunctionStatement`: on every inner form \(M_m(D)\) of \(\mathfrak{gl}_n\) there is a
Schwartz–Bruhat function with value \((-1)^{m-1}K\) at \(0\), for a nonzero constant \(K\) that
depends only on \(F\), \(\psi\) and \(n\), whose orbital integral at each regular elliptic element
with integral minimal polynomial is the reciprocal of the central volume of the torus.
The proof here applies the first theorem to the second, at the same universe level `u`.

In outline, the reduction works as follows. On each side, the germ expansion of the orbital
integrals along the ray \(t^{2k}X\) has a degree-zero coefficient \(b \cdot f(0)\), with a constant
\(b\) that does not depend on the test (`Langlands.HarmonicAnalysis.UnitConjugation.RayGermConstant`).
Equality of the orbital integrals along the rays gives \(b_A f_A(0) = b_B f_B(0)\). Evaluating the
Euler–Poincaré functions of both sides, whose orbital integrals are equal along the rays once the
minimal polynomials are integral, gives \(b_B = (-1)^{n-m} b_A\) with \(b_A \ne 0\).

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
