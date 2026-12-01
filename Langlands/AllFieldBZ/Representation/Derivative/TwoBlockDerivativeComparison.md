# A derivative from the two-block Jacquet tensor

The module works over a nonarchimedean local field package `F` with
topological data `T` and a continuous, nontrivial unitary additive
character \(\psi\) of \(F\) (the Lean type
`Langlands.HarmonicAnalysis.UnitaryAdditiveCharacter`), in the namespace
`Langlands.AllFieldBZ.Derivative`. Throughout, \(a,b>0\),
\(a+b=N\), \(C=(a,b)\) is the two-block shape `BlockShape.ofPair a b`, and
\(J_C\) is the normalized Jacquet functor `T.normalizedJacquetFunctor C`.

## Results

- `subsingleton_derivative_of_jacquet`: if \(J_C(X)\) is subsingleton, then
  the \(b\)-th derivative of \(X\) is subsingleton.
- `derivative_iso_of_twoBlockJacquet`: if \(J_C(X)\) is isomorphic to the
  external tensor of \(A_0\) (on \(\mathrm{GL}_a\)) and \(A_1\) (on
  \(\mathrm{GL}_b\)), then the \(b\)-th derivative of \(X\), transported
  along \(N-b=a\) by `generalLinearRankCast`, is isomorphic to
  \(A_0\otimes \mathrm{topDerivative}(A_1)\) with \(\mathrm{GL}_a\) acting
  on the first factor (`firstFactorFunctor`).
- `subsingleton_derivative_of_twoBlockJacquet`: with the same tensor
  identification, if the top derivative of \(A_1\) is subsingleton, so is
  the \(b\)-th derivative of \(X\).
- `derivative_iso_first_of_twoBlockJacquet`: with the same tensor
  identification, if the top derivative of \(A_1\) has dimension one, the
  cast \(b\)-th derivative of \(X\) is isomorphic to \(A_0\).

## Proofs

`partialDerivativeJacquetComparison` gives a natural isomorphism between
the \(b\)-th derivative followed by the cast \(a+b-b=a\) and the functor
`positiveTwoBlockNormalizedJacquet` followed by the partial derivative
`partialDerivative T ψ a b`. The functor `positiveTwoBlockNormalizedJacquet`
is \(J_C\) followed by pullback along the inverse of the Levi equivalence
`twoBlockLeviContinuousEquiv` to \(\mathrm{GL}_a\times\mathrm{GL}_b\).
Its value on \(X\) has the same underlying vector space as \(J_C(X)\).

For `subsingleton_derivative_of_jacquet`, the quotient map
`partialDerivativeMk` is surjective (`partialDerivativeMk_surjective`), so
the partial derivative of a subsingleton module is subsingleton. The
comparison isomorphism and the private lemma `cast_subsingleton` (a rank
cast does not change the carrier) carry this to the \(b\)-th derivative.

For `derivative_iso_of_twoBlockJacquet`, the private `pairTensorIso`
identifies the restricted external tensor of \(A_0,A_1\) with the binary
exterior tensor `exteriorFunctor.obj (A 0, A 1)`; its linear equivalence is
`Langlands.Shahidi.pairSplit`, and `Langlands.Shahidi.pairSplit_external`
shows that it intertwines the actions. Then
`partialDerivativeExteriorTensor` identifies the partial derivative of the
exterior tensor with \(A_0\otimes\mathrm{topDerivative}(A_1)\). The
isomorphism is the composite of these three.

`subsingleton_derivative_of_twoBlockJacquet` follows because a tensor
product with a subsingleton factor is subsingleton.
`derivative_iso_first_of_twoBlockJacquet` follows by choosing a linear
equivalence of the one-dimensional top derivative with \(\mathbb C\)
(`Module.nonempty_linearEquiv_of_finrank_eq_one`) and using
`Langlands.Derivative.OrderedCuspidalProductNondegeneracy.firstFactorLineEquiv`, which
identifies \(A_0\otimes L\) with \(A_0\) for a line \(L\) on which the
group acts trivially.

## Source

The results combine the two parts of Zelevinsky (1980), Proposition 3.7,
printed p. 182: (a) the partial derivative of \(\sigma\otimes\tau\) is
\(\sigma\otimes\tau^{(m)}\) with \(\tau^{(m)}\) the top derivative, and
(b) the \(m\)-th derivative on \(\mathrm{GL}_{k+m}\) is the partial
derivative composed with the Jacquet functor \(r_{(k,m),(n)}\).

[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)

- `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`
