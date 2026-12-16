# Clozel's transfer with the automorphic occurrence on every datum

The theorem `clozelAutomorphicOccurrenceEveryDatum` in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame` proves
[`ClozelAutomorphicOccurrenceEveryDatumStatement`](HarrisCohomologicalTransferGaloisStatement.md).
For every Kottwitz datum `D` in universe `0` of rank `r + 1`, with `A` finite
over `ℚ`, and every choice of signature charts `C`,
`ClozelAutomorphicOccurrenceStatement D C` holds. Under its hypotheses,
one choice of number field, complex embedding, finite representation,
algebraic representation and small level realizes the transfer, the nonzero
fixed vector for the inverse opposite level and the cohomological automorphic
finite part in degree `r`.

## Proof

After introducing the datum `D`, the charts `C` and the finiteness of `A`
over `ℚ`, the proof applies the reduction
[`clozelAutomorphicOccurrenceReduction`](HarrisClozelAutomorphicOccurrenceReduction.md)
`D C`. Its seven arguments occur in the order specified by
[`ClozelAutomorphicOccurrenceReductionStatement`](HarrisClozelAutomorphicOccurrenceReductionStatement.md)
`D C`.

1. `Langlands.Shimura.HarrisClozel.harrisClozelSupercuspidalGlobalJL`
   (module `Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLProof`),
   which proves `HarrisClozelSupercuspidalGlobalJLStatement`.
2. `Langlands.Shimura.HarrisClozel.harrisClozelRestrictedInvolutionStability`
   (module `Langlands.Shimura.Unitary.HarrisClozelRestrictedInvolutionStabilityProof`),
   which proves `HarrisClozelRestrictedInvolutionStabilityStatement`.
3. `Langlands.Global.Harris.conjugateSelfDualSquareIntegrablePair.{0, 0}`
   (module `Langlands.Global.Arithmetic.HarrisConjugateSquareIntegrablePairProof`),
   which proves `ConjugateSelfDualSquareIntegrablePairStatement.{0, 0}`.
4. `Langlands.Global.Harris.conjugateSelfDualSplitCentre.{0}` (module
   `Langlands.Global.Arithmetic.HarrisConjugateSelfDualSplitCentreProof`),
   which proves `ConjugateSelfDualSplitCentreStatement.{0}`.
5. `Langlands.Shimura.FiniteUnitary.splitPlaceConjugatePair.{0, 0}` (module
   `Langlands.Shimura.Unitary.SplitPlaceConjugatePair`), which proves
   `SplitPlaceConjugatePairStatement.{0, 0}`.
6. `Langlands.Shimura.FiniteUnitary.quasiSplitIsSplitAt.{0, 0, 0}` (module
   `Langlands.Shimura.Unitary.QuasiSplitIsSplitAt`), which proves
   `QuasiSplitIsSplitAtStatement.{0, 0, 0}`.
7. `clozelAutomorphicSimilitudeTransferSupercuspidal D C` (module
   `Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferSupercuspidalProof`),
   which proves `ClozelAutomorphicSimilitudeTransferSupercuspidalStatement D C`.

The last argument uses the very same datum and charts as the reduction.
The supercuspidal component required by the transfer comes from the
square-integrable pair in the third argument, at the specified place `w`.
The reduction uses the component at `w` for this step even though the pair
also gives one at its conjugate.
