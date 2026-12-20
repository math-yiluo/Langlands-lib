# The theta discrepancy on Wigner tests

`IsPlanePhaseMeasure` asks that integration against an adelic measure
agree on all `IsPlaneWignerTest` functions with the phase integral series
multiplied by the real mass of the ambient isometry domain. This is a
hypothesis on the measure. The module derives transformation laws for the
difference between the punctured theta measure and any such measure.

The proofs extend the arguments of `HermitianPlaneTheta` and
`HermitianExtendedLevi` beyond row Schwartz–Bruhat tests. The algebra is
simple and each diagonal coefficient is symmetric and invertible.

* `IsPlaneRowTest.split` transports decay along a real linear homeomorphism
  and a finite homeomorphism by the inverse operator norm bound and
  compactness of inverse images. This applies on both sides of the Fourier
  transform of a Wigner test, since isometries preserve the pairing and the
  Haar measure. `hasSum_planePoisson_isometry` follows from the shifted
  summation formula at zero.
* `quadraticPhaseSeries_planeWigner` uses shifted summability of the
  transform and inversion of the nonzero frequencies. If the punctured
  theta measure is finite on compact sets, its projected growth bounds
  give integrability and the isometry domain has finite measure. Integrating
  Poisson summation gives `planeThetaDiscrepancy_wigner_fourier`.
* `IsPlanePhaseMeasure.discrepancy` identifies the two differences of
  integrals and series. This transfers the Fourier identity and also
  `planeThetaDiscrepancy_levi` for rational right changes of variables
  preserving the test class.
* For a nonempty block over a division algebra with involution of the
  second kind, `summable_planePhaseIntegral_wigner` combines the two
  overlap estimates on a common compact subgroup and applies
  `summable_of_graph_decay`. If multiplication by a continuous function
  of the level class gives another Wigner test, the phase integral series
  thus scales by the value at zero. The theta measure is concentrated at
  the zero level class, so `IsPlanePhaseMeasure.multiplier` gives the same
  scaling for the discrepancy.
