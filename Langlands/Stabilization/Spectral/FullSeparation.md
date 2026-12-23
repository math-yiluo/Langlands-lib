# Separation and invariant support for the full Hecke family

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1204–1206, index the discrete contribution at height
zero by infinitesimal characters and Hecke data away from $V$.
`FullSeparationStatement` uses every pair consisting of an infinitesimal
character and a complex algebra character of the away level Hecke algebra.
`heckeLabel` evaluates that character on the double cosets in level-volume-one
normalization and extends the resulting function by zero off the away group.
The level comes from `AdelicLevels`. Its outside subgroup must be stable
under the twist, with the twisting character trivial on it.

Given a normalized datum and a `ProperFamily`, the statement supplies a
height slice, the geometric and operator results in `ProperInputs`, and
finite enumerations for the Levi classes and their regular classes.
The assertions apply to any matching slice. They assume a Cartan frame
and `CountedDiscreteSpectrum` for the normalized canonical action and
each normalized induced source. These spectral hypotheses require a
resolution of the discrete part at every compact open finite level with
polynomial eigenvalue counts. Construction of the proper family, the
frame and these counts is separate.

Choose any image label $s$ to form the ambient operators of `ProperFamily.terms`.
For a family of restricted tensors the following conclusions hold together.

* The adelic tests and their normalized restrictions to the slice are
  integrable. Every selected main and proper compression for an image
  label is trace class at every frequency. `LabelTraceBound` includes
  integrability of each trace and summability of the integrals of the
  absolute values of the weighted traces across all image labels.
* At any height the coefficient vanishes for labels failing `IsInvariantLabel`.
  This uses the twisted Hecke equation away from $V$ and the shifted
  infinitesimal equation of `InvariantSupport`. At invariant labels the
  main twist and each proper twist carry the respective closed selected
  spaces onto themselves.
* At each radius given by `infinitesimalRadius`, the height-zero
  coefficients over the **invariant pairs** sum absolutely to `atRadius`
  over **all image labels**. This includes the case of no invariant pairs.
* For every image label $j$, `DiscreteTermSeparation` identifies the
  coefficient computed with the same ambient operators with a main
  compression trace and a finite proper sum. The main operator uses the
  character shift of the slice test and the canonical right action,
  composed with the twist. Its `levelSelectedParts` use `canonicalLabel`,
  which equals $j$ when $\xi=1$. Each proper `fibreOp` is trace class.
  Its trace enters with `LeviDatum.coefficient`. The sum equals the
  integral of `mwSum` for every realizing transfer and standard return
  operator. The ambient operators themselves satisfy these requirements.

This combines the compact-level estimates in `CountedDiscreteSpectrum`
with `CountedSeparation`, `FixedRadius`, `ProperFiniteness`,
`InvariantSupport` and `GeometricSelection`. Absolute convergence uses
those estimates in addition to the indexing convention in X.5.1.
