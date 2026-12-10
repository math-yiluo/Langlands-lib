# Images of maps between standard modules and their opposites

Module `Langlands.Representation.Classification.TemperedOppositeImage`.

## Declarations

Let `d` be Langlands data in tempered form on `GL_n(F)` (`TemperedLanglandsDatum`), with
irreducible tempered blocks `π_i` and real exponents `u_1 > ⋯ > u_r`.

- `TemperedOppositeImage.twistedTensor T d` is the tensor product of the twisted blocks
  `ν^(u_i) π_i` (`T.twistedBlocks d.shape d.blocks d.exponent`) as a representation of
  the block Levi. Its upper induction is `d.standardModule`.
- `twistedTensor_eq` identifies it with the real Levi twist `T.leviRealPowerTwist` of the
  untwisted tensor product of the blocks (`RegularHeadExistence.blockTensor_twistedBlocks`).
- `TemperedOppositeImage.isIrreducible_image` shows that for `0 < n` the image of every nonzero
  intertwiner `upper T d.shape (twistedTensor T d) → opposite T d.shape (twistedTensor T d)`
  is irreducible.

## Proof

The proof follows `RegularHeadExistence.canonicalHeadOfRelativeRegularComparison`. The
untwisted tensor product `π` of the blocks is irreducible
(`FiniteTensor.isIrreducible_external` with admissible Schur's lemma) and analytically
tempered on the Levi (`glBlockTensorTempered`). `glTemperedJointSupport` supplies a
refinement `S`, cuspidal data and surjections, and `glRelativeRegularComparison` with the
strictly decreasing exponents gives `m > 0` such that the twist `πt` of `π` has
`HasJordanHolderMultiplicity (innerJacquet T d.shape S πt) τ m` and the same for
`ambientJacquet`. Rewriting with `twistedTensor_eq` transfers the counts, irreducibility and
admissibility (`isIrreducible_leviRealPowerTwist_iff`, `isAdmissible_leviRealPowerTwist_iff`)
to `twistedTensor T d`, and `RelativeOppositeImage.isIrreducible_image` concludes.

## Provenance

Internal assembly of the Library's GL form of Silberger (1978), Lemma 5.6
(`GLRelativeRegularComparisonStatement`) with `RelativeOppositeImage`.
