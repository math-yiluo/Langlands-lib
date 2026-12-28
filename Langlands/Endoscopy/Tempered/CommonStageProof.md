# Proper tempered induction with common cells

The module proves `CommonStageStatement` as the theorem `commonStage`, and
keeps two public lemmas for the word-by-word step.

`commonSupportedWord` proves `Supported` at one table place from the common
rows `CommonRows`, the restricted comparison, residual pairedness, residual
multiplicity freeness, and the second endoscopic character relation `ECR2`
at every tempered key of the residual group that is strictly smaller than
the ambient group. `signedSupportedWord` gives the same conclusion from the
signed rows `SignedRows`: it embeds them into the common rows by choosing
the first alternative of each action hypothesis, `Ordinary` and `Exterior`.
Neither lemma uses the induction hypothesis `Below`; the residual inputs
are hypotheses of the lemmas. `commonStage` applies `commonSupportedWord`
at the words with trivial permutation.

Proof of `commonSupportedWord`. Van Dantzig's theorem, in the form
`LocallyProfiniteProof.vanDantzig`, gives bases of open compact subgroups,
hence the instances `NonarchimedeanGroup` for the group at the place and
for its open identity subgroup. That subgroup is locally compact because it
is open, and the Haar measure on it is the restriction of the Haar measure
of the ambient group (`BaseChange.isHaarMeasure_comap_subtypeVal`). With
these instances the common rows supply signed inducing data and one of two
comparisons.

* On the ordinary branch the action on Whittaker functionals follows from
  `signedPlaceAction` for `Ordinary` or from `commonCell` for `CommonCell`,
  according to the alternative supplied. Together with the selected source
  geometry, and with van Dantzig's theorem for the open compact subgroups of
  the Levi subgroup, this gives the source conditions required by
  `selectedFinite`. The supported comparison among its conclusions is the
  desired relation at the word.
* On the exterior branch `signedPlaceAction` for `Exterior` or
  `exteriorCell` for `ExteriorCell` gives the outer data. The exterior rows
  and the restricted comparison then yield support by `outerSupport`.

Proof of `commonStage`. For the proper presentation the residual parameter
is tempered: by the presentation of the local system, temperedness is a
condition on the blocks, and the blocks of the residual parameter are among
those of the given parameter by the block formula of the presentation. Its
group is strictly smaller than the ambient group. Applying `Below` gives
pairedness, multiplicity freeness and `ECR2` at the residual key and at the
smaller tempered keys. The word calculation therefore supplies all the
support hypotheses of `inducedStage`, which gives the four conclusions:
`Relations`, multiplicity freeness and temperedness of the packet members at
the parameter, and `Realizes` at the presentation.
