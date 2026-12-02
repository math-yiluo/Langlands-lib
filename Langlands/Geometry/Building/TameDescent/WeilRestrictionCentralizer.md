# Centralizer translations under Weil evaluation

Let \(l/k\) be a finite Galois extension of nonarchimedean local fields
with compatible valuations and ramification index \(e\). Write
\(H=R_{l/k}(G)\). For a split torus \(S\to H\) and its evaluated map
\(S_l\to G\), take centralizers \(C\) and \(D\) with the data of
`CentralizerDatum`. The translations defined by their rational
characters satisfy
\[
  \nu_D(z') = e\,\gamma(\nu_C(z)) \qquad (z\in C(k)),
\]
where \(z'\) is the corresponding point of \(D(l)\) and \(\gamma\) is
the real cocharacter base-change equivalence. This is the translation
comparison for axiom V 6 in the normalized building comparison of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Definition 6.1.2 and Proposition 9.11.1(1).

`weilCentralizerMap` factors evaluation on \(C_l\) through \(D\).
The all-test torus centralizer commutes with base change. Evaluating a
point that commutes with the torus on every test preserves those
commutation equations. This gives the factorization through the
represented subgroup \(D\), including its compatibility with the
maps of the split torus. By naturality of scalar extension,
`weilCentralizerMap_rational` identifies the ambient point of \(z'\)
with the Weil image of the ambient point of \(z\).

For a rational character \(\psi\) of \(D\), let \(a\) be the character
of \(S\) whose base change is \(\psi|_{S_l}\). The norm pullback
character \(\chi\) of \(C\) satisfies \(\chi(z)=N_{l/k}(\psi(z'))\).
On \(S(k)\), evaluation of \(\chi\) is the \([l:k]\)-th power of
evaluation of \(a\), by the norm of a scalar. Characters of the split
torus are determined by these points, so
`characterRestriction_weilNormPullback` gives
\(\chi|_S=[l:k]a\).

`weilNorm_localFieldOrder` combines
`normalizedUnitOrder_algebraMap_norm` with the supplied ramification
identity to obtain \(e\,\mathrm{ord}_k(N_{l/k}(x)) =
[l:k]\,\mathrm{ord}_l(x)\). A uniformizer of \(l\) gives \(e>0\).
Evaluating the two centralizer translations against each \(\psi\)
now gives the same real number after cancellation of \([l:k]\).
Injectivity of `Cartan.restrictionEvaluation` for \(D\) gives
`weilCentralizerMap_translation`.
