# Continuity of the period comparison on complex points

Fix a small level `V`, an open subscheme `U` of the base change `X_V ×_F ℂ`
that is connected and locally Noetherian, and a component `c` of `U`. This
module proves that the period comparison is continuous on a period
neighborhood of a complex point of the component.

**Chart data.**
- `chartComplexPoint V U c r` is the complex point of `X_V` attached to a
  complex point `r` of the component. `chartComponent_eq`, `chartPoint_eq` and
  `chartPointLift` relate `r` to the chart point of its field-test arrow (equal
  to `r`, with the chart point as underlying morphism); `chartPointMap` and
  `chartBasePoint` view `r` as a morphism and a geometric point of the component
  scheme, and `chartPointMap_comp_hom` shows it lies over the complex embedding
  of `F`.
- Given a level datum `(X₀, o)` over the component at the base point `r₀` and a
  Weil frame `ξ₀` of its orbit, `chartFamilyData r α` is the pullback along `r`
  of the transport of `(X₀, o)` along an isomorphism `α` of fibre functors from
  `r₀` to `r`, `chartDualData` the dual data used for the pullback, and
  `chartFamilyFrame r α` the base change of the transport of `ξ₀`.
- `chart_period_family`: the period comparison at `r` is the level coordinate of
  the period class of `chartFamilyData r α` with the frame `chartFamilyFrame r α`
  (from `cmHarrisPeriodClassEquiv_chart`).

**Transport along a period neighborhood.** Let `N` be a `ComplexPeriodNeighborhood`
of `X₀` at `r₀` (over the component, a smooth affine complex scheme).
- `chartPath` is the fibre-functor path given by a path of `N` from the base
  point, and `chartNeighborhoodLift` the point of `N` with the chart point as
  underlying morphism (`chartNeighborhoodLift_eq`: it is the original point).
- `chartFamilyFrame_transport` and `chartFamilyFrame_transport_path`: along a
  path of `N`, the pulled-back frame is the rational Tate transport of the
  pulled-back frame at the base point.
- `exists_rat_normalizedForm_transport`, `framePeriodClass_variation_transport`
  and `exists_weilFramePeriod_transport` restate `exists_rat_normalizedForm_of_frameUnit`,
  `framePeriodClass_variation` and `exists_regularFramePeriod` for polarized
  complex actions whose abelian schemes and actions are the fibres of `N` and
  their fibre actions, with frames related by the rational Tate transport.
- `chart_base_data` and `chart_point_data` package the pulled-back data at the
  base point and at every point of `N` (along a path from the base point) in
  this form, with the period comparison at the point.

**Local continuity.** `chart_period_continuous`: the period comparison of the
complex points attached to the points of `N` is continuous. Fix a regular frame
and a regular period at the base point. At each point the transported frame has
the frame unit of the base point (`periodFrameUnit_rationalTateTransport`), so
the normalized forms are rational multiples of the base form; by the constant
sign lemma (`normalizedForm_transported_pos`) the multiples are positive. The
variation lemma then presents every period class by a regular period with the
finite frame of the base period, a positive rational multiple of its twist form,
and the conjugated transported complex structure, which varies continuously
(`continuous_realRegularPeriodHom_transportedFrame`). Continuity follows from
`continuous_periodLevelEquiv_of_twist`.

This supplies the topological part of the complex uniformization of
M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties* (2001), §III.1, printed p. 92 (compare R. E. Kottwitz, *Points on
Some Shimura Varieties Over Finite Fields*, J. AMS 5 (1992), §8). The finite
data are locally constant, and the Hodge structure varies continuously.
