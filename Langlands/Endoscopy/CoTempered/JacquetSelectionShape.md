# The Arthur shape of the selected smaller data in the original Weil labels

Module `Langlands.Endoscopy.CoTempered.JacquetSelectionShape`.

Source: Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), §7.4 "The inductive case (a)" and §7.5
"The inductive case (b)".

In the inductive cases (a) and (b) the scalar equation (⋆) for the original data is reduced to
the same equation for a smaller representation `π₀'` whose parameter is obtained from `φ₀` by
removing and adding blocks (`Langlands.Endoscopy.CoTempered.JacquetBlocks`). Both sides of the
comparison are written with one Arthur shape: the initial strings of the parameter, realized in
one family of Weil representations indexed by the Weil labels `W`. For the original data this
shape is `StarShapeStatement` applied to the realization `c.blocks`. The present module derives
the shape of the smaller data from the same family of Weil representations.

The smaller data are a selection `H : JacquetSelection c C T Z A N Q δ m n`
(`Langlands.Endoscopy.CoTempered.JacquetSelection`) for rank data `A : JacquetRank c.T p`: a
selected summand `H.M` whose factors `H.M.Y.factors` equal `A.factors` (`H.M.factors`), that is,
the factors of the original data with the degree and the parameters `ψ₀`, `φπ₀` of the smaller
inducing member given by `A`, good blocks `H.G`, the
target `Z` with its Weil labels `Z.label`, the alignment `H.aligned` of these labels with the
bases of the good blocks under the original Weil labels, and the retention `H.keep` of the
target's multiset `TableOcc.param T.L Z.occ` in `c.X.φ₀`.

## Contents

### Weil-label models on equal factors

- `transportModel e ρ`: for `e : F' = F` of star factors, a family
  `ρ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (r b)` read as a family on the Weil group
  of `F'`.
- `transportModel_deligne`: if every `ρ b` is trivial on `SL₂`, so is every member of
  `transportModel e ρ`.
- `shape_of_transportModel`: an `InitialFamilyShape` on the factors `F'` in the family
  `transportModel e ρ` is the same `InitialFamilyShape` on `F` in `ρ`.
- `trace_of_base matchWeil basis β β' z hβ hβ' tβ tβ' w`: let `β` and `β'` be Weil–Arthur blocks
  whose Deligne factors are trivial on `SL₂` and whose base is the same Weil class `basis z`.
  Under `InitialWeilMatchStatement`, their values at `(w, 1)` have equal traces. The Weil
  parts `wdWeil` of `β.φ` and `β'.φ` are the values at `(w, 1)` (the `SL₂` coordinate is
  trivial); both are irreducible with the single constituent `basis z`, so
  `InitialWeilMatchStatement` gives mutually inverse matrices `P`, `P'` conjugating one into
  the other, and the trace is invariant under conjugation.
- `transportModel_trace`: the trace condition of `StarShapeStatement` carried to equal factors.
  If the traces of `ρ z` at `(w, 1)` are those of a block `β` with base `basis z` on `F`, then
  the traces of `transportModel e ρ z` are those of any block `β'` on `F'` with base
  `StarFactors.transportNames e basis z`, both blocks trivial on `SL₂`. The proof reduces `e`
  to `rfl` and applies `trace_of_base`.

### Realizations by good blocks

- `realizeGood G names label aligned w z gl dimGL dim φ param degree f values`: the
  `StarCaseRealization` of the case data `⟨X, φ, f, w, z, degree, G.gl, G.co⟩` by the good blocks
  `G : StarGoodBlocks U`, with Weil labels `names`, block labels `label` aligned with the bases
  of the good blocks, standard dimensions `w`, GL label `z`, the multiset
  `φ = ofFamily label (arthurDim ∘ block)` and sign function `f` with the given values. The
  fields `good`, `block`, `identifies`, `trivialDeligne` are those of `G`; `dual` is that of `G`
  in both cases of `X.factors.lift`; the parity condition at the GL label is the parity of the
  good block with that base.

The private helpers `transportGL'`, `transportDim'`, `baseDim'`, `dimOnBlocks'` and
`signsOf` are copies of the private helpers `transportGL`, `transportDim`, `baseDim`,
`dimOnBlocks` and `signs` of `Langlands.Endoscopy.CoTempered.JacquetSelection`: a single GL
constituent and the dimension of a Weil label carried along equal factors, the dimension of the
base of a Weil–Arthur block, the standard dimension at a block of a realization as the dimension
of its Weil label, and a sign function with the prescribed values from `StarGoodBlocksStatement`.

### The smaller data

- `names H`: the original Weil labels `c.blocks.basis` carried to the factors of the selected
  summand along `H.M.factors`.
- `exists_label H j`: every Weil label `Z.label j` of the target is the label `c.blocks.label j'`
  of some block of the original realization. The pair `(Z.label j, arthurDim (block j))` lies in
  the target's multiset, and `H.keep` gives a block of `c.X.φ₀` with the same Weil label.
- `smallerData H good`: the case data `StarCaseData W` on the selected summand `H.M.Y`, with the
  multiset `TableOcc.param T.L Z.occ`, the original standard dimensions `c.X.dim` and GL label
  `c.X.block`, and a sign function chosen from `StarGoodBlocksStatement`. Its degree condition
  is derived from the degree of the residual of `p` (`B.degree`, `H.M.U.degree₀`) and the fact
  that each target label has the standard dimension of its block (from `H.keep`, the original
  realization, and `H.aligned`).
- `smallerRealization H good : StarCaseRealization (smallerData H good) H.M.U`: `realizeGood` with
  the good blocks `H.G`, the labels `names H` and `Z.label`, and the alignment `H.aligned`.
- `shape H good starShape direct matchWeil pres ρ deligne traces`: let
  `ρ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim b)` be a
  family trivial on `SL₂` whose traces at `(w, 1)` on each label `c.blocks.label j` are those of
  the block `c.blocks.block j` of the original realization (the hypotheses of
  `StarShapeStatement` for `c.blocks`). Under `StarShapeStatement`, `DirectSumLStatement`,
  `InitialWeilMatchStatement`, and `B.Presents p.residual`,
  `InitialFamilyShape c.X.D.factors.F c.X.D.factors.E (associatedArtinRep A.ψ₀) ρ
  (initialStrings (TableOcc.param T.L Z.occ))`: the initial strings of the smaller multiset are
  realized in the same family `ρ`, against the Artin representation of the Arthur parameter
  `A.ψ₀` of the smaller inducing member. The Weil group is that of the original factors, which
  `A.factors` keeps. The proof applies `StarShapeStatement` to
  `smallerRealization H good` with the family `transportModel H.M.factors ρ`. Its trace
  condition at a target label `Z.label j` follows from `exists_label` and
  `transportModel_trace`, comparing the original block with the good block `H.G.block j` of the
  same base; `shape_of_transportModel` returns the shape to the original factors.

The family `ρ` is the same on both sides: with it, `StarShapeStatement` for `c.blocks` gives the
shape of `initialStrings c.X.φ₀` against the Artin representation of `c.X.D.factors.ψ₀`, and
`shape` gives that of the smaller multiset.

## What the module does not contain

The module does not construct the family `ρ`; it is a hypothesis. It does not relate the
initial strings of `c.X.φ₀` and of `TableOcc.param T.L Z.occ`, and it does not prove the
equation (⋆) for either side.
