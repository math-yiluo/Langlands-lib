# Weyl conjugation of the scheme block Levis of `GL_N`

Let \(a,b\) be two integer weights on the standard coordinates of
\(\mathrm{GL}_N\), and let \(\tau\) map target coordinates to source
coordinates. Assume \(a(\tau i)=a(\tau j)\) exactly when \(b(i)=b(j)\).
The permutation point of \(\tau^{-1}\) carries the source block Levi to
the target block Levi by conjugation.

`blockLevi_eq_comap_innerIso_permPoint` proves the equality of subgroup
functors on every test scheme. In matrix coordinates, conjugation
permutes both indices by \(\tau\). The entries required to vanish are
exactly the entries between different blocks, so the two membership
conditions agree.

`blockLeviIsoOfPermutation` identifies the target Levi scheme with the
source Levi scheme. The target inclusion followed by inverse conjugation
and the source inclusion represent the same subgroup functor. The
isomorphism of representing objects therefore has the stated
compatibility with the two inclusions.

For block shapes \(B,C\) over a field, this isomorphism supplies
`IsWeylConjugation` for the standard parabolics with these Levi factors.
If \(C=B.\mathrm{permute}(\sigma)\), the inverse coordinate permutation
takes each position \((i,x)\) of \(C\) to \((\sigma i,x)\) of \(B\).
Injectivity of \(\sigma\) gives the condition on block equality.
`isWeylConjugation_blockPermutation` applies the construction to
`B.blockPermutation σ`.

The proof uses the matrix permutation formula in
`GeneralLinearPermutationConjugation` and uniqueness of the schemes
representing a subgroup functor. The resulting conjugation is the
rational Levi conjugation used in `AdelicIntertwiningOperator`.
