# Orbital data with centralizer measures transported from the norm-one tori

The module `Langlands.Stabilization.Elliptic.SL2.TransportedOrbitalData` constructs,
for a trace index `I`, an ambient volume `dg` on `SL₂` and arbitrary torus volumes `V`,
orbital data `OrbitalData I dg` (of `Langlands.Stabilization.Elliptic.SL2.Orbital`)
whose centralizer measures are those transported from `V`, and proves that they satisfy
`OrbitalData.Transported V` of `Langlands.Stabilization.Elliptic.SL2.Measures`. It
assumes, as the hypothesis `TransportersExist I`, that every point of the adelic locus
of a trace is conjugate under `GL₂(𝔸_F)` to the diagonal image of each torus point of
that trace.

## Results

- `AdelicVolume.isMulRightInvariant_full`: the ambient measure of a volume on `SL₂` is
  right invariant. It is a multiple of the Haar measure, which is right invariant by
  the unimodularity of adelic points of connected reductive groups,
  `AdelicGroupPoints.adelicHaarUnimodularity`, applied with
  `GroupScheme.SpecialLinear.isConnectedReductive`.
- `transports_base_iff`: for a torus point `v = ⟨E, z⟩`, a matrix `g` transports the
  diagonal image of `embed (p E).d z` to `y` exactly when
  `conjSL g (embed _ (adelicTorusPoint z)) = y`.
- `transportedMeasure_fibre`: the two torus points of a trace give the same transported
  measure at every point of the adelic locus. By `TraceIndex.fibre` the two points are
  `z` and `z⁻¹` in the same quadratic field, and `transportedMeasure_eq` applies.
- `TransportersExist I` is the hypothesis above: for every torus point `v` and every
  adelic point `x` in `adelicLocus F (group F) (I.cl (I.tr v))` there is `g` with
  `conjSL g (embed _ (adelicTorusPoint v.2.val)) = coordinates F (Adeles F) x`.

Under the hypothesis `htr : TransportersExist I`:

- `chosenTransporter htr t x` is a transporter from the selected torus point
  `I.above t` to `x`, with `chosenTransporter_spec`.
- `centralizerAt htr V t x` is the measure transported from `V` along it;
  `centralizerAt_eq` shows that it equals the measure transported along any transporter
  from either torus point of the trace, and `centralizerAt_properties` that it is a
  regular, right-invariant Haar measure.
- `exists_compatible_quotient`: a compatible measure exists on the quotient of the
  adelic points by the centralizer, by `QuotientIntegration.compatibleMeasureExists`,
  since both the ambient measure and the centralizer measure are right invariant and the
  centralizer is closed.
- `transportedOrbitalData htr dg V : OrbitalData I dg` takes `centralizerAt` as the
  centralizer measures, chosen compatible quotient measures, and chosen representatives
  of the rational and adelic conjugacy classes. Its conjugation condition is
  `transportedMeasure_twistedConj` together with `transportedMeasure_eq`.
- `transportedOrbitalData_centralizer` and `transports_centralizerEquiv` record the
  centralizer measure at the trace of a torus point and the transport property of
  `centralizerEquiv`.
- `transportedOrbitalData_transported`: the constructed data satisfy
  `OrbitalData.Transported V`. A transporter exists by `TransportersExist I`; for every
  transporter `g` the identification is `centralizerEquiv`, which sends each torus point
  `w` to the conjugate by `g` of its embedded matrix, and the centralizer measure is the
  image of `(V E).full` under it by `centralizerAt_eq`.
- `exists_transported`: under `TransportersExist I`, for every ambient volume `dg` and
  all torus volumes `V` there are orbital data `M : OrbitalData I dg` with
  `M.Transported V`; the finiteness instance on `SL₂` is the one carried by `dg`.
