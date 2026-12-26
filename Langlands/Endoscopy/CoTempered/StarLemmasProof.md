# The lemmas of the one-block argument

`StarLemmas`, in `Langlands.Endoscopy.CoTempered.StarTests`, bundles the
reductions and diagram results that the one-block argument of §§6.4–7 of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, uses in `StarTestsStatement`. Each field is a
statement of the Library.

This module proves `starLemmas : StarLemmas` at all universe levels by
supplying, for each field, the theorem of the Library that proves the
corresponding statement:

| Field | Statement | Proof | Module |
| --- | --- | --- | --- |
| `reduction` | `StarReductionStatement` | `starReduction` | `CoTempered.StarReductionProof` |
| `select` | `StarSelectStatement` | `starSelect` | `CoTempered.StarSelectProof` |
| `existence` | `HighlyNonTemperedExistenceStatement` | `highlyNonTemperedExistence` | `CoTempered.HighlyNonTemperedProof` |
| `removal` | `GoodPartReductionStatement` | `goodPartReduction` | `CoTempered.GoodPartReductionProof` |
| `gamma` | `SumGammaStatement` | `Parameter.sumGamma` | `Parameter.SumGammaProof` |
| `induction` | `StarPacketFamilyStatement` and `StarInductionStatement` | `starPacketFamily` and `starInduction` | `CoTempered.StarPacketFamilyProof`, `CoTempered.StarInductionProof` |
| `chain` | `StarChainStatement` | `starChain` | `CoTempered.StarChainProof` |
| `scalar` | `StarScalarStatement` | `starScalar` | `CoTempered.StarScalarProof` |
| `good` | `StarGoodBlocksStatement` | `starGoodBlocks` | `CoTempered.StarGoodBlocksProof` |
| `values` | `GoodPartValuesStatement` | `goodPartValues` | `CoTempered.GoodPartValuesProof` |
| `mixed` | `StarMixedActionStatement` | `starMixedAction` | `CoTempered.StarMixedActionProof` |
| `one` | `OneBlockStatement` | `oneBlock` | `CoTempered.OneBlockProof` |
| `summand` | `StarSummandStatement` | `starSummand` | `CoTempered.StarSummandProof` |
| `diagram` | `StarDiagramStatement` | `starDiagram` | `CoTempered.StarDiagramProof` |
| `image` | `SelectedApplicationStatement` | `selectedApplication` | `CoTempered.SelectedApplicationProof` |
| `standard` | `SelectedStandardStatement` | `selectedStandard` | `CoTempered.SelectedStandardProof` |
| `classicalDiagram` | `ClassicalDiagramStatement` | `MainDiagram.classicalDiagram` | `CoTempered.ClassicalDiagramProof` |

Module names are given relative to `Langlands.Endoscopy`. The proofs are in
the namespace `Langlands.Endoscopy.CoTempered`, except
`Langlands.Endoscopy.Parameter.sumGamma` and
`Langlands.Endoscopy.CoTempered.MainDiagram.classicalDiagram`.

Every one of these theorems is universe polymorphic, so each field is
obtained by instantiating its universe levels at those required by
`StarLemmas`. No further argument is involved.
