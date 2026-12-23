# From orbital data to a comparison on an ordered split

`CalibratedSplitStatement` combines the normalization calculation in AGIKMS,
Appendices D.3–D.5 (pp. 183–195), with the connected test convention in
Remark 1.6.2(3) (pp. 22–23). This is a sufficient criterion for a local
comparison over the canonical local field structure of a finite extension
of $\mathbb Q_p$. Fix a connected classical packet, a Whittaker datum, an
ordered split, and coordinates for the three connected packets. The two
factors use their base data for the restriction of characters.

`SplitCalibration` records the following data in a single constructor.

* There are germ models on the source and product, a distinguished source
  regular orbit and a pair of Whittaker data at each regular product orbit.
  The groups are nonarchimedean, the actions are continuous and commute
  with scalars, and the two nilpotent fibres satisfy `OrbitFiber`.
  `WhittakerLattices` is required at the distinguished orbit and every
  regular product orbit.
* There are corresponding orbital rows, with the coset volume and Fourier
  integral identities, the common rank, local transfer in the **unaveraged**
  coordinates, and simultaneous square shifts along a contracting ray.
  The target regular slices have weight one. The source slice calculation
  uses the splitting weights and gives one at the distinguished orbit.
  The full weights use the Whittaker normalization. The epsilon factor
  equals the quotient of the three spectral Tate factors, with the
  classical trace forms, Cartan lines, torus actions and decomposition of
  the product form required in `CalibratedGermsStatement`.
* The source and the two separate factor involutions have `OuterLift`s.
  The source rows and product rows transform together for each factor,
  as expressed by `CoupledRows`.

Suppose `UnitMultiplicity` holds at the source datum and at every datum
on each of the two factors. Then there are `SplitGerms` for the given
coordinates with **averaged** matching, including symmetry on the source
and separately on the factors. The result is conditional on the orbital
and lattice data. It requires neither a pairing calculation on the factors
nor a spectral transfer identity.
