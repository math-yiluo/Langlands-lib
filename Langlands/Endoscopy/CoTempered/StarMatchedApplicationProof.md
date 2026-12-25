# Returning the scalar calculation to the original packet

`Langlands.Endoscopy.CoTempered.starMatchedApplication` proves
[`StarMatchedApplicationStatement`](StarMatchedApplication.md) with the same
universe parameters. It takes the implications listed in
`StarMatchedApplicationLemmas`, applies them on the degree restriction, and
proves both conclusions for the original local system `L`.

Throughout, write `R = StarBounded.cut G.degree L` and write `F`, `U'` and `C`
for the restrictions `StarBounded.field`, `StarBounded.family` and
`StarBounded.coordinates` of the common field, the Aubert family and the
packet coordinates. A key `x` is *in range* when `InRange G x` holds, that is,
`x.G = G` or `x.G.degree < G.degree`, and `x` is co-tempered.

## Restricting the inputs

`StarMatchedStepsStatement`, applied to the hypotheses on `L` and to the branch
models, gives `StarPacketSteps` for `R.ops G.extension`. The remaining inputs
are moved to `R` one at a time.

- `StarBoundedInputsStatement` at the bound `G.degree` gives `PacketInput` and
  `TemperedInput` for `R`.
- The first conclusion of `StarJacquetTableStatement`, used with
  `StarSpectralStatement`, `LocalIndependenceStatement` and the Jacquet
  criterion of `StarJacquetRules`, gives the pairing bijections
  `StarTablePairings R G`.
- The first half of `StarBoundedDistinguishedStatement` gives ECR2 for `R` at
  every co-tempered key `G.key ψ`.
- `StarBoundedFamilyStatement` shows that `U'` is assigned, since the
  assignment of `U` is part of `StarRowModels`.
- `StandardRange` for the restricted table is rebuilt clause by clause from the
  hypothesis on `L`. `StarBounded.table` changes only the packets, so the
  block catalog and the parameter data in the six clauses are unchanged.

## Swap assembly and swap geometry

Apply `SwapAssemblyStatement` with `SwapAssemblyLemmas` and with the GL
identities `EqualExponentStatement` and `CoTemperedRowsStatement`, which are
the first two components of `Langlands.Endoscopy.UntwistedGL.identity`. Its
inputs are `R`, the restricted packet, tempered and ECR2 hypotheses, `U'`, the
coordinates `C`, the field models `F.M`, the restricted `StandardRange`, and
the hypotheses `SwapAnalysis`, `Y` and `ChartAnalysis` of the statement. It
returns three things:

1. `Factors Y` for the charts.
2. `Normalized` and `ResidualScalars` at every presentation of every key in
   range.
3. For each such presentation `p`, a `SwapGeometry` `Z`, with
   `SwapGeometry.Reflection Z` when `p.t = 1`.

`SwapGeometryStatement` is then applied to `R`, with the restricted packet,
tempered and pairing inputs and the assigned family `U'`. At every co-tempered
key `x` with `x.G.degree ≤ G.degree` and `x.G = G ∨ x.G.degree < G.degree`, it
gives three conclusions. The packet of `x` in `R` is multiplicity free. Swap
geometries at all presentations of `x` give `DualInduction`. For a realized
one-factor presentation, the reflection and `HasStarTests` give the condition
`DiagramStages` for every splitting.

## The one-summand tests

Let `x` be in range, `p` a presentation of `x` with `p.t = 1`, and `N` counting
data with `Realizes p N`. The degree identity `p.balance` writes
`x.G.degree` as the residual degree plus the sum of the dimensions of the GL
blocks of `p`. Each dimension is a product of two positive numbers (`lPos`,
`arthurPos`), and there is one block. Hence the residual key has degree
strictly below `x.G.degree ≤ G.degree` (`StarMatchedApplication.residual_lt`).
The swap geometry `Z` at `p` shows that the residual key is co-tempered.
`SwapGeometryStatement` at the residual key, through the alternative of
smaller degree, then shows that the residual packet is multiplicity free.

`StarFieldTestsStatement` with `StarFieldTestLemmas` is applied to the packet
steps, the hypothesis `StarOneDiagram` for this realization, the normalization
of `p` and residual multiplicity freeness. It gives `HasStarTests` for `p` and
`N`. Multiplicity freeness of the packet of `x` then gives `Distinguished` for
every splitting.

The first conclusion follows. For `x` in range, `x.G.degree ≤ G.degree`, and
the second half of `StarBoundedDistinguishedStatement` reduces
`StarDistinguishedAt L x` to `StarDistinguishedAt R x`. That is the statement
just proved.

## The scalar relation at the top

Fix a co-tempered parameter `ψ` of `G`. The key `G.key ψ` is in range through
its first alternative. The second half of `StarBoundedStatement` reduces
`(L.ops G.extension).Scalar (G.key ψ)` to the same relation for
`R.ops G.extension`.

`ScalarReductionStatement` gives this relation from the restricted packet,
tempered and pairing inputs, the assignment of `U'`, `DualInduction` at the top
key, and a tower for every realization and splitting at the top key with the
maximal tests `DiagramStages R G U'`. Dual induction comes from the second conclusion of
`SwapGeometryStatement`, fed with the swap geometries of the assembly. The
towers come from `PacketChartsStatement` with these maximal tests, the charts
`Y` and `Factors Y`. Its hypothesis at each key `x` in range consists of four
parts:

- `Compatible`, through `StarMatchedApplication.compatibleAt`. A key over the
  extension of `G` has the form `⟨H, rfl, ψ⟩`. If `H = G`, the second half of
  `AubertRestrictionStatement`, proved by
  `Langlands.Endoscopy.CoTempered.aubertRestriction`, gives compatibility from
  `PacketInput` and dual induction. If `H.degree < G.degree`, the lower-degree
  part of `PacketInput` gives `Relations H ψ`, whose `ALIR` component begins
  with `Compatible`.
- Multiplicity freeness, from `SwapGeometryStatement`.
- `Normalized` and `ResidualScalars`, from the swap assembly.
- For one-factor presentations, the condition `DiagramStages` for every
  realization and splitting. This is the third conclusion of
  `SwapGeometryStatement`, applied to the swap geometry, its reflection and
  the `HasStarTests` obtained in the previous section.

## Mathematical origin

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`. Section 7, which starts on p. 119, proves the
scalar equation (⋆) of Corollary 6.5.2 (pp. 118–119) for co-tempered
parameters. It uses the reduction to maximal parabolics (Lemma 6.2.1), the key
lemma comparing the two inductions (Lemma 6.3.2) and the highly non-tempered
summands of Lemma 6.4.2. Remark 6.5.3 applies the corollary to parameters of
smaller standard dimension. The proof here follows that arrangement. The
assembly and the charts take the place of Lemmas 6.2.1 and 6.3.2, the field
tests apply the one-summand test, and residual keys lie strictly below the
degree of the induction. The proof adds no mathematical input beyond the
implications in `StarMatchedApplicationLemmas` and the theorems
`aubertRestriction` and `UntwistedGL.identity`.
