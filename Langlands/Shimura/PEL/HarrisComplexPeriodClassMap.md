# Period classes of polarized complex actions with Weil levels

This module defines the period class of a complex point of the Harris CM
tower, starting from a representative: a polarized complex abelian scheme with
a rational action of `A` and a level orbit of Weil-compatible Tate frames.

- `ComplexWeilFrame X` is the type of Weil-compatible finite-adelic frames, for
  the Harris trace form, of the Tate module of `X` at the identity point.
- `polarizationSign` and `polarizationRiemannForm` come from
  `ComplexPolarizationRiemannStatement` (a hypothesis of this module): the
  Riemann form of the polarization, whose exponentials are the finite Weil
  pairings with a fixed sign (`polarizationRiemannForm_spec`).
- `weilRegularFrame X η` is a rational regular frame chosen with the help of
  the Weil frame `η`. Over the finite adeles, `η` identifies the regular module
  with the Tate module. This gives the dimension comparison from which a
  rational regular frame exists (`rationalRegularPeriodEquiv`); the frame is a
  choice and is not otherwise determined by `η`. `exists_framePeriod` gives a
  regular period of `η` with respect to this frame and the polarization
  Riemann form when the Lie determinant condition holds. It uses
  `HarrisRealHodgeComparisonStatement` and the finite Weil–Riemann formula
  `polarizationRiemannForm_spec`.
- `framePeriodClass K X hX η` is the class at a level `K` of that regular
  period. `framePeriodClass_eq_classOf`: it is the class of the regular period
  of `η` for any rational regular frame.
- Equality at a fixed level: `framePeriodClass_eq_of_iso` compares Weil
  frames `ηX`, `ηY` of two polarized complex actions related by an equivariant
  rational isomorphism `e`. If `ηY(z) = e(ηX(z · b))` for every `z`, with `b`
  in `K`, the two classes at `K` agree. `framePeriodClass_eq_of_scalarRight` is
  the corresponding statement at the inverse-opposite level of a Harris level
  `U`: there `ηY(z) = e(ηX(k z))` for an element `k` of the level subgroup of
  `hodgeLevelFunctor U`, which acts on `𝔸_f ⊗ A` by right multiplication by a
  unit.
- `isWeilFramePeriod_translate`: precomposing a Weil frame with right
  multiplication by `b` replaces its regular period by the translate by `b`,
  whose frame is the old frame multiplied on the left by `b`.
- `dataPeriodClass` is the class, at the inverse-opposite level, of a
  representative with a level orbit of Weil frames. It does not depend on the
  frame in the orbit (`dataPeriodClass_eq`). Representatives related by a
  polarized rational isogeny that carries the first level orbit to the second
  have the same class (`dataPeriodClass_eq_of_levelIso`). Such an isogeny
  carries the polarization to a rational multiple of the other polarization
  (`PolarizedWeilLevel.Multiple`). Transport between levels is described by
  `dataPeriodClass_map`: transporting a representative along a level arrow
  with element `g` translates its class along the arrow of inverse-opposite
  levels with element `g⁻¹`.
- `numericalPeriodClass` is the induced map on classes of numerical
  representatives at `Spec ℂ`, with `numericalPeriodClass_classOf` and
  `numericalPeriodClass_map` (compatibility with the transporter maps).

This is the map from complex points to the double coset space in
R. E. Kottwitz, *Points on Some Shimura Varieties Over Finite Fields*, J. AMS 5
(1992), §8, pp. 398–400, and M. Harris and R. Taylor, *The Geometry and
Cohomology of Some Simple Shimura Varieties* (2001), §III.1, printed pp. 91–92.
