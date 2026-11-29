# Scalar extension of tangent coefficients in multiplicative Weil restriction

Let \(A\) be a commutative ring with an algebra map to a field \(K\).
Let \(C\) be a finite projective commutative \(A\)-algebra, \(B\) a finite
commutative \(K\)-algebra and \(e:K\otimes_A C\simeq B\) a \(K\)-algebra
equivalence. Write \(W=\operatorname{Res}_{C/A}\mathbf G_m\) and
\(W'=\operatorname{Res}_{B/K}\mathbf G_m\) for `WeilGm.groupScheme`, and
identify their Lie modules with \(C\) and \(B\) by
`WeilGm.lieCoefficientEquiv`.

`WeilGm.lieCoefficientEquiv_baseChange` follows a tangent vector \(X\) of
\(W\) with coefficient \(c\in C\) through three steps. Its dual-number
coefficients are extended from \(A\) to \(K\) (`lieKernelMapLinear` along
\(A\to K\)). The result is read as a tangent vector of the base change
\(W_K\) by the inverse of `Lie.kernelBaseChangeLinearEquiv`. It is then
carried to \(W'\) by the differential of the Weil base-change isomorphism
`algebraBaseChangeIso` followed by `congrIso e`. The theorem states that the
resulting tangent vector has coefficient \(e(1\otimes c)\in B\).

When \(A\) is a domain with fraction field \(K\), the generic isomorphism of
`WeilGm.integralModel A K C B e` is exactly this composite of Weil
isomorphisms. `WeilGm.lieCoefficientEquiv_lieMap` states that the actual Lie
map `IntegralModel.lieMap` of this model sends a tangent vector with
coefficient \(c\in C\) to the generic tangent vector with coefficient
\(e(1\otimes c)\in B\). The Lie map is the composite above by definition, so
the proof is the base-change formula.

The proof of the base-change formula compares the two Weil restriction
point equivalences on affine test schemes. Restricting the base of an affine
\(K\)-test to \(A\) leaves its underlying spectrum and its global functions
unchanged. On tensor units the comparison sends \(c\otimes t\) to
\(e(1\otimes c)\otimes t\). For the dual-number test, the map on the test
algebra extends both dual-number coefficients from \(A\) to \(K\). Extracting
the \(\varepsilon\) coefficient then gives the formula. The tensor
calculations are proved on pure tensors and extended by addition.

This is the Lie version of the integral-point comparison for the Weil
restriction. It gives the ambient scalar-extension calculation in the
induced-torus case \(T=\operatorname{Res}_{\ell/k}\mathbf G_m\) of the proof
of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
B.6.9, printed pp. 673–674 (one-based PDF pp. 704–705). There the Lie
algebra \(\mathfrak t(k)\) of \(T\) is read in the coordinate \(\ell\).

- Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`
- SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`
