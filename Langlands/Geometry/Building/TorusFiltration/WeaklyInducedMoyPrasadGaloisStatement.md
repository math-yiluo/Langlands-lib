# Galois equivariance of the comparison for weakly induced tori

`WeaklyInducedMoyPrasadGaloisStatement` concerns a nonarchimedean local field
\(F\), its maximal unramified extension \(K=F^{\mathrm{ur}}\) with integers
\(O\), and an \(F\)-torus \(S\) whose base change \(T=S_K\) is weakly induced.
The affine instances in the statement follow from the torus hypotheses on
\(S\) and \(T\) by `SplittingAssembly.isAffine_of_isTorus`.

For \(0<r\le s\le 2r\), write \(e\) for the comparison
`minimalCongruentMoyPrasadOfWeaklyInduced` of minimal congruent quotients
\(T(K)_r/T(K)_s \simeq \mathfrak t(K)_r/\mathfrak t(K)_s\). The statement
quantifies over \(\sigma\in\operatorname{Gal}(K/F)\),
\(g\in T(K)_r\), and \(X\in\mathfrak t(K)_r\). If \(e[g]=[X]\), then
\(\sigma g\in T(K)_r\) and \(\sigma X\in\mathfrak t(K)_r\), with
\(e[\sigma g]=[\sigma X]\) for those conjugate representatives.
The point action is `rationalConjugate F K S.toGrp σ`. The Lie action is
the semilinear `Lie.baseChangeGaloisEquiv F K S.toGrp σ`, transported to
`GenericLie O T.toGrp` through `GenericLie.equiv`. Lean writes the
Lie class using `Multiplicative.ofAdd` since \(e\) is a multiplicative
equivalence. At \(r=s\) both quotients are trivial, and the conclusion
still includes the depth-\(r\) memberships.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Proposition B.6.9 (printed pp. 673–675, PDF pp. 704–706) gives the natural
weakly induced comparison for \(0<r<s\le 2r\). Corollary B.10.13 (printed
p. 692, PDF p. 723) identifies the minimal congruent and standard
filtrations in this setting. The proof of Theorem 13.5.1 (printed
pp. 475–476, PDF pp. 506–507) invokes B.6.9 on the torus under condition (1)
and uses equivariance over \(K\) in the descent to the base field.
The proposition expresses this torus equivariance on representatives
for the constructed comparison and includes the equal-depth endpoint.
