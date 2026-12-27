# Translation in the source functional of the regular Arthur entry

`Langlands.Endoscopy.Tempered.ArthurTranslationStatement` specializes the
Jacquet comparison with a specified cell \(B\) and inducing functional
\(\omega\). For a lift \(w\), a section \(C\) of the Arthur integral and
a unit \(\lambda\), take the operator obtained by applying the regular
common-Levi entry, translating by the lift and multiplying by
\(C.\epsilon(0,1/2)/\lambda\). The conclusion gives continued Jacquet
values \(\Lambda,\Lambda_w\) on \(B\) for the original and transported
inducing representations and the identity
\[
  \Lambda_w(Rf)=\Lambda(I(\delta^{-1})f).
\]
Here \(I\) is the right action on the original induced representation.

The assumptions are closedness of the Levi, smoothness of the inducing
representation, regularity of the Arthur integral at that representation,
nonvanishing of its half-point epsilon factor and `ArthurTranslation`.
The latter places the lift representative, \(\delta\) and the long
representative of \(B\) in the compact subgroup. It specifies an exponential
line, both Jacquet continuations and a meromorphic unnormalized entry on
that line. A meromorphic scalar and the unnormalized entry agree with the
section's factor and integral on a set accumulating in the complex plane.
The decomposition of the line over the inversions has transported pairs,
the specified Weyl factor, and analytic half-point epsilon matching at
zero. An independently accumulating set gives `TranslatedSteps`.

For \(\delta=1\) the steps can use the original entry. The other option
requires \(\delta^{-1}\) to preserve the Whittaker datum. It uses the
residual lift from the conjugate parabolic and `Conjugator.untranslate`
on the very same unnormalized operator. The source functional is conjugated
and the target is pulled back along the canonical alignment. Evaluating
the rank-one coefficient relation on the left translate of \(f\) then
puts the right translate of \(f\) in the source functional. It leaves the
original target and normalization in the comparison.

This is an internal analytic step for AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, Theorem 1.8.1(1), p. 27,
with the normalization of §1.7, pp. 24–25, and the factorization on p. 151.
For the determinant-minus-one case, the conjugate Jacquet functional
composed with left translation gives the displayed right-hand side by
`Parabolic.conjFunctional_left`. The statement leaves the geometric choice
of \(\delta\), verification of the rank-one data and the inducing extension
to applications.
