# The cocycle relation for normalized self-intertwiners

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedUniformSelfIntertwinerCocycle`
and does not prove it.

## Statement

For a `RationalBorelModel` `M` with a `RationalRootModel` for `R`, a unitary unramified
character \(\chi\) and \(w,v\) in its stabilizer \(W_\chi\): if \(A\), \(A'\) and \(A''\) are
self-intertwiners of \(I(\chi)\) normalized along every admissible deformation
(`IsUniformlyNormalizedSelfIntertwiner`, see
[UnramifiedUniformNormalization](UnramifiedUniformNormalization.md)) for \(w\), \(v\) and
\(wv\), then \(A''=A\circ A'\).

## Source

Keys, *Reducibility of unramified unitary principal series and class-1 representations*,
Math. Ann. 260 (1982), §2, printed p. 398: with appropriate choices of the coset
representatives, the normalized operators satisfy the cocycle relation
\(\mathcal A(w_1w_2,\lambda)=\mathcal A(w_1,w_2\lambda)\,\mathcal A(w_2,\lambda)\) with no
condition on the lengths of \(w_1\) and \(w_2\). For \(w_2\in W_\lambda\) the middle character
\(w_2\lambda\) is \(\lambda\), which gives the relation stated here. The representatives are
those in the maximal compact subgroup \(K\), which are determined up to \(M\cap K\) (Casselman,
*The unramified principal series of p-adic groups I*, Compositio Math. 40 (1980), p. 391), and
for an unramified character the integrals do not depend on this choice.
