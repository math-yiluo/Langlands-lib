# Variation of the regular period with the rational frame

Throughout, the Riemann form of a polarized complex action is its
polarization Riemann form (`polarizationRiemannForm` of
`HarrisComplexPeriodClassMap`), obtained from
`ComplexPolarizationRiemannStatement` (a hypothesis) and linked to the
polarization by the finite Weil–Riemann formula. Normalized period forms are
taken with respect to this Riemann form. `exists_regularFramePeriod` and
`framePeriodClass_variation` also take `HarrisRealHodgeComparisonStatement` as
a hypothesis.

- `exists_regularFramePeriod`: every rational regular frame of a polarized
  complex action satisfying the Lie determinant condition, with a Weil frame,
  has a regular period.
- `exists_rat_normalizedForm_of_frameUnit`: two polarized complex actions with
  Weil frames and rational regular frames giving the same frame unit have
  normalized period forms that are rational multiples of each other. Both forms
  become unit multiples of the reference form after right multiplication by the
  same finite-adelic unit, so `exists_rat_of_frameForms` applies.
- `framePeriodClass_variation` (**variation of the period with the rational
  frame**): let `X` and `Y` be polarized complex actions with Weil frames and
  rational regular frames `f_X`, `f_Y` with the same frame unit, assume that
  `Y` satisfies the normalized Lie determinant condition
  (`PositiveObjectCondition` for the reflex structure, hypothesis `hY`), and
  let `x` be a regular period of `f_X`. If the normalized form of `X` is
  positive at one real vector against the conjugated complex structure of
  `f_Y`, then the
  period class of `Y` is the class of a regular period with the finite frame of
  `x`, the conjugated complex structure of `f_Y`, and a twist form that is a
  positive rational multiple of the twist form of `x`. The determinant
  condition `hY` gives a regular period of `f_Y` with the prescribed Hodge
  type (`exists_regularFramePeriod`); positivity at the one vector gives the
  sign of the rational multiple (`rat_pos_of_positive`).

Along a period neighborhood the frame units of transported frames are constant
(`periodFrameUnit_rationalTateTransport`), so this lemma presents all period
classes of a neighborhood with frozen finite data, which is the key to their
continuity.
