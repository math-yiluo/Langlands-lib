# Scalar actions on the actual segment tensors

This module works over an arbitrary nonarchimedean local field with
topological datum `T`. Let \(A\) be a supercuspidal representation of
\(\mathrm{GL}_r\), let \(\nu = |\det|\) be the normalized determinant
character, and let \(m\) be the number of blocks of the uniform shape.

- `twistedFactor T A s` is the twist \(\nu^{s} A\), again supercuspidal.
  `twistedFactors T A order` is the family of block representations whose
  block \(i\) is \(\nu^{\mathrm{order}(i)} A\). For the identity order this is
  the increasing family \(A, \nu A, \ldots, \nu^{m-1} A\) of a segment, as in
  Zelevinsky (1980), §3.1, printed pp. 180–181.
- `exists_hasScalarCharacter` gives a character \(\omega\) of \(F^\times\) by
  which the scalar matrices act on \(A\). It is the restriction to scalars of
  the central character supplied by the admissible Schur lemma
  `admissibleSchur_centralCharacter`.
- `tensor_scalar` computes the action of the separating block scalar
  `separatingScalar` on the external tensor of `twistedFactors T A order`: it
  is multiplication by `segmentScalar T ω r m order.symm`. Block \(i\) has
  scalar character \(\omega\cdot\nu^{\mathrm{order}(i)}\), and the published
  block-scalar formula `blockTensor_blockScalarLevi` multiplies these values.
- `transported_tensor_scalar` computes the same action after the Weyl
  transport of the tensor along a minimal permutation \(w\) conjugating the
  uniform Levi onto itself: it is multiplication by
  `segmentScalar T ω r m (blockPerm F w * order.symm)`. This uses
  `transport_blockTensor_blockScalarLevi`, which evaluates the transported
  block scalar in the permuted block coordinates.
- `tensor_irreducible_cuspidal` states that the external tensor of
  `twistedFactors T A order` is irreducible and cuspidal for the uniform
  Levi, by the all-field cuspidal tensor theorem `glCuspidalTensor`.

Together with `segmentScalar_injective` and `blockPerm_injective` of
`Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetScalars`,
these formulas show that the transports along distinct minimal
self-conjugating permutations carry distinct scalars for the separating
element. The external tensor and transport conventions are those of
Bernstein and Zelevinsky (1977), §§1.6–1.7, printed p. 443, and the
transports are the pieces of the geometric lemma, §2.12, printed p. 448.
