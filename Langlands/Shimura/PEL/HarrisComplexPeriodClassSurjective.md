# Surjectivity of the period class map of numerical classes

Every regular period is the period of a complex point: the regular Hodge
structure of a period is algebraized to a polarized complex abelian scheme with
a rational action and a Weil frame.

- `harrisForm_mul_frame`: if `g · s · σ(g) = c`, right multiplication by `g`
  carries the twist by `s` of the extended reference form to `c` times the
  reference form.
- `periodAlgebraization` is a Harris–Taylor algebraization of the regular
  Hodge structure of a period (`HarrisAlgebraizedPeriods`, using the
  algebraization half of `ComplexRiemannStatement`); `periodDualData`,
  `periodPolarizationEquiv` and `periodPolarization` supply the dual and the
  polarization whose Riemann form is the algebraized form (through
  `ComplexPolarizationRiemannStatement`), with `periodPolarization_spec`.
- `periodAction_injective`, `periodNormalizedForm_eq`,
  `periodRiemannForm_adjoint` and `periodObject_involutionCompatible` check the
  action, the normalized form (the twist of the reference form by the unit of
  the period) and the Rosati compatibility. `periodObject` is the resulting
  polarized complex action; it satisfies the Lie determinant condition
  (`periodObject_good`) and the numerical condition (`periodObject_num`), and
  its Riemann form is the algebraized form
  (`polarizationRiemannForm_periodObject`).
- `periodFrame_form`, `periodWeilFrame` and
  `isWeilFramePeriod_periodWeilFrame`: the finite frame of the period gives a
  Weil-compatible Tate frame whose regular period is the original period.
- `rightOrbit_mem_fixedPoints` and `periodData`: the level orbit of this frame
  is a level datum (the monodromy at the identity point is trivial).
- `numericalPeriodClass_surjective`: every period class at the inverse-opposite
  level is the period class of a numerical class.

This is the surjectivity part of the description of complex points in
R. E. Kottwitz, *Points on Some Shimura Varieties Over Finite Fields*, J. AMS 5
(1992), §8, pp. 398–400, via Riemann's theorem on the algebraization of
polarizable complex tori.
