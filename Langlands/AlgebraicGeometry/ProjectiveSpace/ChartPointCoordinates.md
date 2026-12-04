# Homogeneous coordinates of rational points of projective space in every degree

Module `Langlands.AlgebraicGeometry.ProjectiveSpace.ChartPointCoordinates`, namespace
`Langlands.AlgebraicGeometry.ProjectiveSpace`. It imports
`Langlands.AlgebraicGeometry.ProjectiveSpace.CoordinateEvaluation`,
`Langlands.AlgebraicGeometry.ProjectiveSpace.RationalPointZeros` and
`Langlands.AlgebraicGeometry.LinearSystem.CoordinateIdentity`.

Let `K` be a field and `ProjectiveSpace K n` the polynomial Proj of
`K[X₀, …, Xₙ]`. A rational point `p : Spec K ⟶ ProjectiveSpace K n` over `Spec K`
has normalized homogeneous coordinates `pointCoordinates n p hp : Fin (n + 1) → K`
(module `RationalCoordinates`). The module shows that these coordinates describe the
point in every degree: a homogeneous polynomial lies in the homogeneous prime of the
point exactly when it vanishes at the coordinates. It also computes the value at such a
point of the section of the chart `D₊(Xⱼ)` attached to an element of the chart algebra.
These are the facts needed to read off the ratio coordinates `xᵢ / xⱼ` of a point of a
projective variety from sections of the structure sheaf.

## Results

- `coordinateChartMap_awayMk`: let `a : Fin (n + 1) → K` with `a j ≠ 0`, and let
  `coordinateChartMap n a j hj` be the `K`-algebra map from the chart algebra of
  `D₊(Xⱼ)` (the degree-zero part of `K[X][1/Xⱼ]`) to `K` given by evaluation at `a`.
  For `h` homogeneous of degree `d`, it sends the fraction `h / Xⱼ ^ d` to
  `eval a h * (a j)⁻¹ ^ d`.
- `hasCoordinates_chartPoint`: the point `chartPoint n j (coordinateChartMap n a j hj)`
  of the chart `j` determined by this evaluation has homogeneous coordinates `a` in the
  sense of `HasCoordinates` (module `RationalPointZeros`): for every `d` and every
  homogeneous `h` of degree `d`, `h` lies in the homogeneous prime of the point if and
  only if `eval a h = 0`.
- `hasCoordinates_pointCoordinates`: for a rational point `p` with
  `hp : p ≫ projectiveSpaceToSpec K n = 𝟙 _`, the point `p (closedPoint K)` has
  homogeneous coordinates `pointCoordinates n p hp`.
- `mem_coordinateOpen_iff`: `p (closedPoint K)` lies in the coordinate open
  `projectiveSpaceCoordinateOpen K n j = D₊(Xⱼ)` if and only if
  `pointCoordinates n p hp j ≠ 0`.
- `appLE_awayToSection_specMap`: for any graded ring `𝒜`, an element `t` of positive
  degree `e`, and a ring map `φ` from the degree-zero localization `Away 𝒜 t` to a ring
  `R`, the section of the basic open `D₊(t)` attached to `r ∈ Away 𝒜 t` by
  `Proj.awayToSection`, pulled back along `Spec.map φ ≫ Proj.awayι 𝒜 t` to the global
  sections of `Spec R`, corresponds to `φ r` under `ΓSpecIso`.
- `chartPoint_appLE_awayToSection`: the special case of the chart `D₊(Xⱼ)` of
  projective space and a `K`-algebra map `φ` to `K`: the pulled-back section attached
  to `r` has value `φ r` at the point `chartPoint n j φ`.

## Proofs

`coordinateChartMap_awayMk` unfolds the evaluation of a fraction under
`Localization.awayLift` (`Localization.awayLift_mk`).

For `hasCoordinates_chartPoint` the degree-zero case is direct: a homogeneous `h` of
degree `0` is a constant `C c`; it lies in the prime iff `c = 0`, because a prime ideal
contains no unit. In positive degree `d`, membership of `h` in the homogeneous prime is
the complement of membership of the point in the basic open `D₊(h)`
(`mem_asHomogeneousIdeal_iff_not_mem_basicOpen`). The preimage of `D₊(h)` in the chart
`D₊(Xⱼ) ≅ Spec (Away (Xⱼ))` is the basic open of the fraction `h / Xⱼ ^ d`
(`Proj.awayι_preimage_basicOpen`), and its preimage under the point is the basic open
of `eval a h * (a j)⁻¹ ^ d` in `Spec K`. The closed point lies there iff this value is
nonzero, that is, iff `eval a h ≠ 0`, because `a j ≠ 0`.

`hasCoordinates_pointCoordinates` applies this to the chart index
`pointChartIndex n p hp`, where the normalized coordinate equals `1`, together with
`chartPoint_coordinateChartMap`, which identifies `p` with the chart point of its
coordinate evaluation. `mem_coordinateOpen_iff` is the case `h = Xⱼ` of degree `1`.

`appLE_awayToSection_specMap` rewrites the basic open as the range of `Proj.awayι`, uses
`awayι_appLE_awayToSection` (module `LinearSystem.CoordinateIdentity`) to identify the
pulled-back section with the global section `r` of `Spec (Away 𝒜 t)`, and concludes with
the naturality of `ΓSpecIso`.

## Provenance (derived)

The results are the standard description of the rational points of `ℙⁿ` over a field by
homogeneous coordinates up to scaling, and of the coordinate ring of the chart `D₊(Xⱼ)`
as the ring of degree-zero fractions `h / Xⱼ ^ d`. The statements are internal to the
Library: they are formulated through `HasCoordinates`, `pointCoordinates`, `chartPoint`
and `Proj.awayToSection`, and proved from Mathlib's description of `Proj` by the charts
`Proj.awayι`.
