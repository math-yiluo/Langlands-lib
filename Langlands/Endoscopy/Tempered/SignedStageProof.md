# Returning the two signed comparisons to the local system

The module `Langlands.Endoscopy.Tempered.SignedStageProof` proves
`Langlands.Endoscopy.Tempered.signedStage : SignedStageStatement`. The
statement is the proper induction step of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, §§1.5–1.6 and §1.10, with the generic action of Appendix D,
Theorem D.2.1 and Remark D.2.2 supplied at each word through `SignedRows`. The
proof combines four results: `inducedStage` (`InducedStageStatement`),
`signedPlaceAction` (`SignedPlaceActionStatement`), `selectedFinite`
(`SelectedFiniteStatement`) and `outerSupport` (`OuterSupportStatement`). Its
only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Auxiliary lemmas

* `group_basis`: a locally compact, totally disconnected Hausdorff topological
  group is a `NonarchimedeanGroup`. Van Dantzig's theorem
  (`LocallyProfiniteProof.vanDantzig`, applied to
  `isLocallyProfinite_of_mathlib`) gives a compact open subgroup inside every
  neighbourhood of the identity.
* `smaller_relations`: from `(L.claims C).Below G`, every key `y` whose group is
  strictly smaller than `G` and whose parameter is tempered has a paired packet,
  a multiplicity-free packet and the second endoscopic relation `ECR2` for the
  transfers of `L`.
* `supported_word`: at a `TablePlace` `P`, if the residual packet is paired and
  multiplicity free and `ECR2` holds at the smaller tempered keys of the residual
  index, then `SignedRows restricted` together with `restricted` gives
  `InducedLabels.Supported P.R P.p P.z`.

## Proof of `supported_word`

The instance arguments of `SignedRows` are supplied first. The ambient group
is nonarchimedean by `group_basis`. The identity subgroup `P.H` is open, hence
locally compact. The restriction of the ambient Haar measure to it is a Haar
measure (`BaseChange.isHaarMeasure_comap_subtypeVal`), and `group_basis`
makes it nonarchimedean. The three residual hypotheses then give a
`SignedSource` `D` and one of the two alternatives. `signedPlaceAction` applied
to `D` gives the ordinary Whittaker invariance and the exterior implication.

* In the connected alternative there are a selected source `Y₀`, a target `X`,
  admissibility, `D.Ordinary Y₀.N Y₀.η`, `Y₀.Geometry`, `SelectedTest Y₀ X` and
  `X.FiniteRows`. Except for two fields, `SelectedSource.Conditions` is copied
  from `Y₀.Geometry`. The equation field is the ordinary invariance of
  `signedPlaceAction` at `(Y₀.N, Y₀.η)`. The cofinality field holds because van
  Dantzig's theorem in the Levi `P.R.linear.Levi P.p` puts a compact open
  subgroup inside every open subgroup. `selectedFinite` then gives, among its
  conclusions, `Supported P.R P.p P.z`.
* In the exterior alternative `D.Exterior` and `ExteriorRows` are given.
  The exterior implication of `signedPlaceAction` gives `P.OuterData`, and
  `restricted` gives the summed comparison through the field `summed`.
  `outerSupport` applied with the presentation and temperedness from `D` and
  with the remaining fields of `ExteriorRows` gives `Supported P.R P.p P.z` as its
  first conclusion.

## Proof of `signedStage`

Fix the data of the statement and the presentation `q`. Temperedness of the
residual key follows from the presentation property `L.presents`. Every block of
the residual block list is a block of the original parameter by `q.blocks`, and
the original parameter is tempered. The `InductionInput` field `proper` gives
`0 < q.t`, so `Presentation.proper` turns `q` into a proper induction and its
residual group is strictly smaller than `G`.
`smaller_relations` then makes the residual packet paired and multiplicity free.
The same lemma gives `ECR2` at every smaller tempered key.

The conclusion is that of `inducedStage` at `L`, `C`, `G`, `φ`, `q` and `A`.
It remains to prove `Supported (L.ops G.extension) q z` for each word `z` with
trivial permutation. The hypothesis of the statement gives an automorphism `τ`
of the identity subgroup and `SignedRows (C.restricted G)` at
`wordPlace L G φ q z τ`. The place has the table, transfers, operators, key and
presentation of the local system, so `supported_word` at this place gives the
required supported equality. It uses the restricted comparison of the statement
and the residual facts above.
