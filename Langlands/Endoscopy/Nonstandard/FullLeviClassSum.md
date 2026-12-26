# The positive class sum at the full Levi subset

The module `Langlands.Endoscopy.Nonstandard.FullLeviClassSum` (namespace
`Langlands.Endoscopy.Weighted.FullLevi`) evaluates the positive value of a
rational class sum built from an integral model
(`RationalLie.ofModel`, `Langlands.Endoscopy.Weighted.RationalLie`) as a
positive sum of orbital integrals in the sense of
`Langlands.Endoscopy.Nonstandard.UnitRealizationSteps`. At the full Levi subset
the relative flat is zero, so the Arthur weights are all one and the weighted
integrals are ordinary orbital integrals of the lattice indicator.

## Arthur weights at the full Levi subset

- `pairedProjectedWeight_of_eq_bot`: on the zero subspace the projected hull
  of a nonempty finite family has volume one: both the hull and the unit
  parallelepiped of an orthonormal basis are the whole zero space, and the
  latter has volume one (`OrthonormalBasis.volume_parallelepiped`).
- `arthurWeight_eq_one`: for a local Lie family `U` at a local Levi datum with
  Levi subset `Set.univ`, every Arthur weight of `U.family.data b` equals one.
  By `LocalLieFamily.weight` the weight is a projected weight in the relative
  flat, which is `U ⊓ Uᗮ = ⊥` here (`Submodule.inf_orthogonal_eq_bot`).

## Two families of orbit representatives

For a group `R` acting on `L`, a set `S ⊆ L` and two families
`P : C → L`, `Q : ι → L` that both represent the `R`-orbits in `S` exactly
once (`LieOrbitRepresentatives`):

- `repsMap hP hQ c` is the index of the `Q`-representative of the orbit of
  `P c`, and `mem_orbit_repsMap` says that `P c` lies in its orbit;
- `repsEquiv hP hQ : C ≃ ι` is this map, bijective since each orbit has exactly
  one representative in each family; `mem_orbit_repsEquiv` restates the orbit
  property.

## Orbital integrals at conjugate points

`positive_orbital_eq` is `StabilizerConjugation.positive_orbital_conj`
(`Langlands.Endoscopy.Weighted.StabilizerConjugation`) for points `a`, `b`
with `x⁻¹ • a = b`, stated for arbitrary measurable structures on stabilizers
and quotients that are Borel.

## The positive value

- `ambientHaar_eq`: a Haar measure `dg` on the rational points of `A.group`
  giving mass one to the integral points of a model `M₁` equals the
  normalized Haar measure `groupHaar M₁` (uniqueness of Haar measure,
  `haarMeasure_unique`).
- `positiveValue_ofModel`: let `point : C → A.lie` be a finite family with
  closed stabilizers that represents the rational orbits in
  `stableToralClass A.pin X` exactly once, and let the Arthur weights of the
  vertex family `Y` for the measure `dv` all be one. Then for every choice
  `m` of measures of `RationalLie.ofModel M₁ point closed dv Y`, every
  `D : StableFamily dg X` with `dg` as in `ambientHaar_eq`, and the test `f`
  equal to the indicator of the Lie lattice of `M₁`,

    `(RationalLie.ofModel M₁ point closed dv Y).positiveValue m = positiveSum D f`.

  Proof: reindex the sum over `C` along `repsEquiv` to the indices of `D`.
  For a class `c` choose `g` with `g • D.point (e c) = point c`. The
  discriminant factors agree since the Lie discriminant is invariant under
  rational conjugation (`LeviDescentActual.lieDiscriminant_smul_rational`).
  The weighted integral of the model is the orbital integral of `f`, because
  the Arthur weights are one and the model test is the lattice indicator. The
  measures `m` are compatible with `groupHaar M₁ = dg`, and so are those of
  `D`; so `positive_orbital_eq` shows that the products of the positive
  stabilizer mass with the orbital integral agree at `point c` and at
  `D.point (e c)`.
