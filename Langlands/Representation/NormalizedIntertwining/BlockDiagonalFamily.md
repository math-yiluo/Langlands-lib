# The rational family of a block-diagonal operator built in stages

Let `w = blockDiagonalPermutation B S σ` permute the inner blocks of every outer block `g` by
`σ g`, with blocks `δ g` of the inner shapes, and let `Q g` be rational families
(`RationalFamily`) for `σ g` on `δ g`, with identity source parameters. This module builds a
rational family `stagesFamily T B S δ σ Q` for `w` on the flattened blocks, over the flattened
parameters `u'`.

## Parameters

- `unflatParameter B S u'` reads the inner parameters `j ↦ u' (e ⟨g, j⟩)` of a flattened
  parameter; `flatParameter_unflat` and `unflat_flatParameter` say that it is inverse to
  `flatParameter`.
- `familyCastIn u'` and `familyCastOut u'` are the casts (`inducedCast`) between the induced
  representations at `u'` and at `flatParameter (unflatParameter u')`, at the source and at the
  target of `w`. They act on values as the identity.

## Numerator

`stagesNumerator u'` is the composite: cast in, `coarseStagesEquiv⁻¹` at the inner parameters
`v = unflatParameter u'`, the outer induced map `inducedBlockMap (fun g => (Q g).num (v g)) 0`
of the inner numerators, induction in stages for the permuted inner data, the target
identification `blockDiagonalTargetCast v` (module `BlockDiagonalTransport`), and cast out.

## Chart numerator and its polynomiality

- `chartRange` (module `CompactChartRange`) is the subspace of compact restrictions of
  sections; `chartRangeProjection` is a linear projection onto it (a complement exists by
  `Submodule.exists_isCompl`), equal to the identity on it (`chartRangeProjection_apply`).
- `innerChartAction χ` applies, to a tensor of inner compact charts, the inner chart
  numerators of the `Q g` at the projected characters `projectCharacter g χ`, evaluates at the
  identity of the maximal compact subgroup (`chartEvalOne`), regroups and casts to the target
  of `w`.
- `stagesChartNumerator χ` sends a compact chart `φ` of the flattened datum to
  `k ↦ innerChartAction χ (stagesForwardChart (projection φ) k)`.
- `stagesNumerator_chart`: the compact restriction of `stagesNumerator u' f` is
  `stagesChartNumerator (χ_{u'}) (compactRestriction f)`. The value of the numerator at `k`
  is computed by `inducedCast_eval`, `coarseStagesEquiv_eval` and
  `inducedEval_inducedBlockMap`; `stagesTensorEvaluation_map_num` rewrites the evaluation at `1`
  of the inner numerators by the inner chart identities `(Q g).chart`; and the double chart is
  the forward chart of the compact restriction (`doubleChart_stages`).
- `stagesChartNumerator_polynomial`: the chart numerator is a polynomial operator family on
  all parameter characters. Each inner chart numerator pulled back along
  `blockParameterInclusion` is polynomial (`Unnormalized.IsPolynomialOperatorOn.pullback`), so is
  their tensor product (`IsPolynomialOperatorOn.piTensorMap`) followed by the fixed regrouping,
  and the forward chart of a fixed vector takes finitely many values
  (`stagesForwardChart_range_finite`, from `compactRestriction_range_finite`), so
  `IsPolynomialOn.comp_finiteRange` applies.

## Denominator and the family

- `stagesDenominator` is the product over `g` of the inner denominators pulled back along
  `blockParameterInclusion` (`Unnormalized.regularPullback`); `regularEval_stagesDenominator`
  evaluates it at `u'` as `∏ g, (Q g).denAt (unflatParameter u' g)`.
- `stagesFamily` packages denominator, chart numerator and numerator. The denominator is not
  identically zero: at `flatParameter t`, with `t g` a point where `(Q g).den` does not
  vanish, it is a product of nonzero numbers.
- `stagesFamily_denAt` and `stagesFamily_isRegularAt`: the family is regular at
  `flatParameter u` whenever every `Q g` is regular at `u g`.
