# Compact uniform-growth families on the norm-one group

`Langlands.Automorphic.GroupSchemeFunctions.CompactGrowthFamilyNormOneStatement`
fixes an embedded Lie atlas of the archimedean norm-one subgroup and a
space `UniformGrowthFrechetSpace` of rational-invariant functions with
one finite level and one growth exponent. The level is an open
subgroup of the finite adelic group. For a compact subset of this
space, its restrictions to \(G(\mathbb A)^1\) have a common open
compact finite level and have smooth archimedean slices. All
norm-one differential words are bounded by powers of the same
matrix height with one exponent. Each word has one constant for the
whole compact family.

`exists_norm_normOneDifferential_le_weightedDerivative` is the
underlying pointwise comparison for a single function. For every
linear combination \(D\) of norm-one differential words there is an
element \(a\) of the adelic enveloping algebra such that, for every
\(f\) in the space and every \(x \in G(\mathbb A)^1\),
\[
  |D f(x)| \le \bigl\| (a f)\,\|\cdot\|^{-R} \bigr\|_\infty \, \|x\|^R ,
\]
where \(\|\cdot\|\) is the matrix height, \(R\) the growth exponent of
the space, and the supremum norm is that of the continuous linear map
`weightedDerivativeCLM` for \(a\). Because `weightedDerivativeCLM` is a
continuous linear map, the factor in front of \(\|x\|^R\) is a
continuous seminorm of \(f\).

## Provenance

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein
series* (2024), §7.1, pp. 210–211 (PDF pp. 24–25), describes the
fixed-level uniform-growth spaces through the bounds for all
enveloping derivatives at one growth rate. The Lean input is the
Library's version with the adelic matrix height and the topology
induced by its weighted derivatives. The registered journal PDF is
`bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`,
SHA-256
`6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.

Arthur, *An introduction to the trace formula* (2005), §13, p. 70
(PDF p. 82), describes the fixed-level \(C^r\) spaces and uniform
temperedness on the norm-one group over \(\mathbb Q\).
The Library version uses `IsNormOneCr` and `normOneDifferential` on
the corresponding actual groups over a number field. The registered
volume is `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` with
SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
The restriction and uniformity statement is derived from these
constructions.

## Lean proof

`compactGrowthFamilyNormOne` intersects the given level with a
compact open subgroup of the finite adelic group. Rational and
finite-level invariance restrict to the norm-one group. The
archimedean slice through a norm-one point is the restriction, along
the smooth subgroup inclusion, of an ambient slice translated by a
fixed infinite adelic point.

The derivative at the identity of the inclusion sends each norm-one
basis tangent vector to an ambient tangent vector. The chain rule
`groupDirectionalValue_comp_hom` identifies differentiation in the
norm-one direction with the restriction of the corresponding ambient
derivative. The real generator rule for `adelicEnvelopingAction`
implements this ambient derivative on the full adelic function space.
Multiplication and addition extend the comparison to a word and then
to a finite linear combination of words.

For each such combination, the associated ambient weighted
derivative is a continuous linear map into the bounded functions
with the supremum norm. Its image of the given compact set has
bounded norm. The word comparison gives the resulting bound after
restriction. The height has a uniform positive lower bound, which
allows increasing the common exponent \(R\) to \(\max(R,0)\).

`exists_norm_normOneDifferential_le_weightedDerivative` takes for
\(a\) the same ambient combination of words. The word comparison
identifies \(D f(x)\) with the value at \(x\) of \(a f\). That value,
divided by \(\|x\|^R\), is one coordinate of the bounded function
\((a f)\,\|\cdot\|^{-R}\), so it is at most its supremum norm. The
height is positive, so multiplying by \(\|x\|^R\) gives the bound.
