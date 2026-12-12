# Translated evaluation on smooth induced sections

`coverTranslatedSectionEvaluation` applies a linear map \(L\) to the inverse
left translate of each normalized section. Its value at \(g\) is
\(L(F(g\,\cdot))\).

`coverTranslatedSectionEvaluation_smooth_bound` assumes that \(L\) is bounded
by a finite tuple of compact right derivative norms. A right derivative in
the translate variable conjugates its direction by the inverse of the compact
argument. Applying the bounded composition lemma to the tuple of compact
derivatives gives a smooth function and a bound for every output derivative.

`continuous_coverTranslatedSectionMap` uses this bound when the output
functions satisfy the covariance of a second induced section space.
On the lifted maximal compact, products of compact arguments stay in the
compact group. Expanding the conjugated directions in a finite Lie algebra
basis gives continuity of the tuple in supremum norm. The bound then gives
continuity of each target coordinate.

This is the same-group version of the translated-restriction argument in
`CoverInductionInStagesSmoothness` and `CoverInductionInStagesContinuity`.
