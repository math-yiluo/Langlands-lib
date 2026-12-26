# A measured presentation of a twist

This module combines the representative comparison and the integral adjoint action in Waldspurger, §5.4, pp. 153–155. It concerns a single member of the surviving family with its own ambient centralizer.

`CoverMap.pinnedPresentation` assumes the standard charts on the original centralizer, the character and level conditions, exponential decomposition, evaluation in the specified measures, and `Refined.Factors` for a common pinned chart. It uses `Factors.compare` to identify the transfer coefficient of the representative and its transporter with the base scalar of this twist times the common Lie factor. The resulting `TwistPresentation` retains this scalar.

`AdjointModel.changes_of_motion` lifts an integral adjoint element to a section and uses the torus factorization to fix the split torus of the arrangement. The rational correction from `AdjointModel.correction` works on the whole cover. Its restriction to the face gives the required transport by `CellRestriction.ofMotionInvariant`.

`changes_of_normalized` applies this transport on every face for every choice of measures in the presentation. The normalization on the given twist and the original standard charts imply `MotionInvariant` by `ClassChart.NormalizedAt.motionInvariant`. No absolute evaluation of the base scalar or separate mass-one hypothesis on the covering stabilizers is required.

The source diagram is unramified throughout. The result gives a change of variables for the individual integrals. It makes no claim of a nontrivial multiplier for the Lie factor or of ramified cancellation.
