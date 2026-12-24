# The scalar inputs of the mixed realizations in a fixed family

The module `Langlands.Endoscopy.CoTempered.MixedComponentScalarInputs` reduces the scalar
part of the hypotheses `MixedComponentLift.FamilyRealizations` and
`MixedComponentScalar.FamilyModels` to the inputs `MixedBranchRows.AmbientInputs` of the
ambient comparison. It states no open statement: every declaration is proved from results
in the Library.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (cited as AGIKMS). In §7.6
case (c), in good type, the induction step applies Lemma 4.4.4 to the pair of ambient
parameters `(y, x)`. This needs a comparison `U : MixedPairing.Comparison J y x` with the
field and factor inputs `MixedBranch.Factors`: the signs `β` of Proposition 4.5.2 and
Corollary 4.5.3 at `0` and at `s₁ = U.move.symm (p.component p.flipAll)`, and the factor
inputs for every hatted family. In the Library, `MixedBranchRows.AmbientInputs` collects
the inputs from which `MixedAmbientComparisonStatement` builds such a comparison. The
family table `MixedComponentBranch.FamilyTable` refers to the comparison only through its
identification `U.move` of the endoscopic labels and its duality `U.dual`.

## Hatted families

Throughout this section, `E : MixedGamma.Expansion c.X C X` is an expansion, and "hatted"
means `MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg`. The inputs `whole` and `plus` of
`AmbientInputs` ask for the total character of every hatted family. Since all hatted
families have the same total character, one hatted family suffices.

- `sameTrace_hatted`: assume `HattedTraceStatement`. Let `Z` be a family with
  `SameTrace Z Y₀.X` for one hatted family `Y₀` of `E.A`. Then `SameTrace Z Y.X` holds for
  every hatted family `Y` of `E.A`. This is the form of `AmbientInputs.whole`.
- `sameTrace_hatted_castSucc`: the same with the last member removed. If
  `SameTrace Z (fun i => Y₀.X i.castSucc)`, then `SameTrace Z (fun i => Y.X i.castSucc)` for
  every hatted `Y`. The last member of every family in `MixedSplit.Family` is
  `swapRep c.X.D.factors.gl` (fields `glDim` and `gl`), so `SameTrace.castSucc` applies.
  This is the form of `AmbientInputs.plus`.

## The scalar inputs at an expansion

From here on the setting is that of `MixedComponentLift`: a local system `L`, a case `c`
with chain `C`, and a pair `P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)`
with ambient keys `P.y` and `P.x`.

- `ScalarAt P E Q`: there are inputs `I : MixedBranchRows.AmbientInputs E` for the pair
  `(P.y, P.x)` (with transfers `L.transfer K` and presentation `P.p`) such that every
  comparison `U : MixedPairing.Comparison (L.transfer K) P.y P.x` with `U.move = I.move`
  and `U.dual π` equal (`HEq`) to `I.Jd.dual _ π` for all `π` has the property `Q`.
- `ScalarAt.factors`: assume `MixedBranchRows.Lemmas`. Then `ScalarAt P E Q` gives a
  comparison `U` with `Nonempty (MixedBranch.Factors E U)` and `Q U`. This is
  `MixedBranchRows.AmbientInputs.exists_factors_and`.

## Realizations and models

- `Realizations P N D I b ρ` is `MixedComponentLift.FamilyRealizations P N D I b ρ` with one
  change. In good type, the conjunct "there is a comparison `U` with
  `Nonempty (MixedBranch.Factors E U)` and
  `Nonempty (MixedComponentBranch.FamilyTable (D.action mark.realizes F) I U ⟨A.occ,s⟩)`"
  is replaced by `ScalarAt P E Q`, where `Q U` is the second of these two properties.
  The other hypotheses and conclusions are the same: the compatibility conditions on the
  selected data, the refined model `StarRefinedAt` in both types, and in good type the
  second product `MixedComponentProducts.FamilySecond`.
- `familyRealizations`: assume `MixedBranchRows.Lemmas`. Then `Realizations P N D I b ρ`
  implies `MixedComponentLift.FamilyRealizations P N D I b ρ`, by `ScalarAt.factors`.
- `Models L c C` is `MixedComponentScalar.FamilyModels L c C` with `FamilyRealizations`
  replaced by `Realizations`. As there, `dual = id`, and the coordinates `A` give the
  standard-module label `A.b` and the representations `A.ρ`.
- `familyModels`: assume `MixedBranchRows.Lemmas`. Then `Models L c C` implies
  `MixedComponentScalar.FamilyModels L c C`, by `familyRealizations` at every row.

## Use

- The coordinates `MixedScalar.Coordinates L c C` in `Models` can be given by
  `MixedScalar.Coordinates.ofBasis`.
- In `AmbientInputs`:
  - the key changes `keys s` can be given by
    `MixedKeyRows.RowPair.keyChangeOfMatchingData`;
  - the hypotheses `nonvanishing` and `nonvanishing'` can be given by
    `MixedKeyNonvanishing.nonvanishing_pos`;
  - `whole` and `plus` can be given by `sameTrace_hatted` and `sameTrace_hatted_castSucc`
    from one hatted family.

## Lean notes

The universe parameters of `ScalarAt` are `u g r i o w t v k a l uc ul n`. Those of
`Realizations`, `familyRealizations`, `Models` and `familyModels` are the parameters of
`MixedComponentLift.FamilyRealizations` followed by `n`, the universe of the infinitesimal
data `R₀` of `AmbientInputs`. The packet table is `L.table K`, at level `max g r`, so
`AmbientInputs` and `MixedBranchRows.Lemmas` are used at `r := max g r`.
