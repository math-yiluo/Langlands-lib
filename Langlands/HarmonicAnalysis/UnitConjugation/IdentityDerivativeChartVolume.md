# Unit Haar volume of small chart images with identity derivative

Let `F` be a field with an ultrametric absolute value whose closed balls are
compact (`NormedField F`, `IsUltrametricDist F`, `ProperSpace F`), for example
`ℚ_p` or any nonarchimedean local field. Let `C` be an associative `F`-algebra with
a finite basis `b : Module.Basis ι F C`, carrying its module topology. The
coordinates of `v ∈ C` are `b.equivFun v ∈ ι → F`, with the sup norm, and the
coordinate box of radius `ρ` is

`X_ρ = {v ∈ C | ‖b.equivFun v‖ ≤ ρ}`.

The module computes the Haar measure of the unit group `Cˣ` on the image of a
small coordinate box under a chart with identity derivative. The unit Haar
measure attached to an additive Haar measure `μ` on `C` is the definition

`unitHaarOfAdditive C μ = (μ.comap Units.val).withDensity (g ↦ (distribHaarChar C g)⁻¹)`,

where `distribHaarChar C g` is the factor by which left multiplication by `g`
scales additive Haar measure on `C`. When `F` is a nonarchimedean local field,
this factor is `|det L_g|_F`, where `|·|_F` is the normalized absolute value of
`F` (the scaling factor of additive Haar measure on `F`), so `η` is the
classical measure `dg = |det L_g|_F⁻¹ dX` on the units of a finite-dimensional
algebra. The norm of `F` used for the coordinates may differ from `|·|_F`. For
example, the square of the usual absolute value on `ℚ_p` is also a proper
ultrametric norm, and the module uses only the Haar factor, never a
determinant. `reducedTraceUnitHaar` (in `InnerFormEllipticGermIdentityStatement`)
is this measure for `μ` the self-dual measure of the reduced-trace pairing, by
the same formula. Below, `η = unitHaarOfAdditive C μ`.

The result is the volume computation behind normalizing a Haar
measure on a centralizer by a tangent volume, as in Kottwitz's
normalization of centralizer measures through Cayley boxes
(`CentralizerTangentVolume`, in `KottwitzOrbitalCentralizer`).

## Hypothesis on the chart

The chart is a function `φ : C → C` with `φ 0 = 1` and identity derivative at
`0` in the following strong sense. There are `r > 0` and `K ≥ 0` such that
for all `v, w` with coordinate norms at most `r`,

`‖b.equivFun ((φ v - φ w) - (v - w))‖ ≤ K · max(‖b.equivFun v‖, ‖b.equivFun w‖) · ‖b.equivFun (v - w)‖`.

The motivating example, when `2` is invertible in `F` (for instance in
characteristic zero), is the Cayley map `Y ↦ (1 + Y/2)(1 - Y/2)⁻¹`, which is
regular at `0` with value `1` and differential the identity. This module does
not verify the hypothesis for any particular chart. A purely pointwise bound on
`φ v - 1 - v` would not be enough, because it does not control the image
measure.

## Main results

- `exists_unitMeasure_chartImage_eq`: there is `r₀ > 0` such that for every
  `0 < ρ ≤ r₀`, every value `φ v` with `v ∈ X_ρ` is a unit, and
  `η {g ∈ Cˣ | ∃ v ∈ X_ρ, φ v = g} = μ X_ρ`.
- `exists_eq_smul_unitMeasure`: for the same small `ρ`, every left-invariant
  measure `ν` on `Cˣ` that is finite on compact sets equals
  `(ν S_ρ / μ X_ρ) • η`, where `S_ρ` is the set of units `φ v` with `v ∈ X_ρ`.
  Thus a Haar measure on `Cˣ` is determined by its value on one small chart
  image.

## Auxiliary results

- `exists_norm_equivFun_mul_le`: multiplication is bounded in coordinates. Some
  `M ≥ 0` has `‖b.equivFun (u v)‖ ≤ M ‖b.equivFun u‖ ‖b.equivFun v‖` for all
  `u` and `v`. Expanding `u` and `v` in the basis, one can take `M` to be the
  sum of the coordinate norms of the products `b i * b j`.
- `norm_equivFun_one_add_mul`: if `M ‖b.equivFun u‖ < 1`, left multiplication
  by `1 + u` preserves the coordinate norm. The perturbation `u v` is strictly
  smaller than `v`, so the ultrametric inequality is an equality.
- `isUnit_one_add_of_norm_equivFun`: such an element `1 + u` is a unit. Left
  multiplication by it is injective, hence bijective in finite dimension, and
  `Algebra.lmul_isUnit_iff` concludes.
- `unitHaarOfAdditive`: the definition above.
- `norm_sub_le_max_of_ultra`: the ultrametric inequality for differences.
- `basisHomeomorph`, `basisHomeomorph_apply`: the coordinate isomorphism is a
  homeomorphism `C ≃ₜ (ι → F)` for the module topology.
- `isClosed_coordinateBox`, `isCompact_coordinateBox`,
  `coordinateBox_mem_nhds`: coordinate boxes are closed and compact, and those
  of positive radius are neighbourhoods of `0`.
- `image_coordinateBox_eq`: if `ρ ≤ r` and `K ρ ≤ 1/2`, then
  `φ '' X_ρ = {c | ‖b.equivFun (c - 1)‖ ≤ ρ}`, the translate `1 + X_ρ`.
- `distribHaarChar_eq_one_of_norm_equivFun`: if `M ‖b.equivFun (g - 1)‖ < 1`,
  then `distribHaarChar C g = 1`.

## Proofs

**Image of a box** (`image_coordinateBox_eq`). Taking `w = 0`, the hypothesis
bounds `φ v - 1 - v` by `K ‖v‖² ≤ ‖v‖` on `X_ρ`. By the ultrametric inequality,
`φ v - 1 = v + (φ v - 1 - v)` lies in `X_ρ`. Conversely, let `c` satisfy
`‖b.equivFun (c - 1)‖ ≤ ρ`. In coordinates, the map

`T a = b.equivFun (c - φ (b.equivFun.symm a)) + a`

sends the closed ball of radius `ρ` of `ι → F` into itself, by the same
ultrametric estimate. On that ball it is Lipschitz with constant `K ρ ≤ 1/2`,
because `T a - T a'` is minus the coordinate vector of
`(φ v - φ v') - (v - v')`. The ball is complete, so the Banach fixed point
theorem (`ContractingWith.exists_fixedPoint'`) gives a fixed point `a`. A fixed
point means `φ (b.equivFun.symm a) = c`.

**Trivial modulus near `1`** (`distribHaarChar_eq_one_of_norm_equivFun`). Let
`Λ = X_1`. Left multiplication by `g` preserves the coordinate norm, so
`g • Λ = Λ`. For the reverse inclusion, `w = g (g⁻¹ w)` and `g⁻¹ w` has the
same norm as `w`. The set `Λ` is compact and a neighbourhood of `0`, so it has
positive finite additive Haar measure. The space `C` is second countable as
the homeomorphic image of `ι → F`, so the Haar measure is regular, and
`distribHaarChar_eq_of_measure_smul_eq_mul` gives `distribHaarChar C g = 1`.

**Volume** (`exists_unitMeasure_chartImage_eq`). Let `M` be the multiplication
bound and take `r₀ = min(r, 1/(2(K + M + 1)))`. For `0 < ρ ≤ r₀`, the set of
chart points is the preimage under `Units.val` of `1 + X_ρ`, which is closed.
Every element of `1 + X_ρ` is a unit with trivial modulus, so the density is
`1` on this set. Since `Units.val` is an open embedding
(`finiteAlgebra_isOpenEmbedding_unitsVal`), hence a measurable embedding, the
`η`-measure of the set is the `μ`-measure of `1 + X_ρ`. By translation
invariance this is `μ X_ρ`.

**Normalization** (`exists_eq_smul_unitMeasure`). The unit group is locally
compact, Hausdorff, second countable and totally disconnected, because it
embeds openly in `C ≃ₜ (ι → F)` and an ultrametric space is totally separated.
So `unitHaarDensity` shows that `η` is a Haar measure. Uniqueness of
left-invariant measures (`isMulLeftInvariant_eq_smul`) gives `ν = c • η` with
`c = haarScalarFactor ν η`. Evaluating on `S_ρ` gives `ν S_ρ = c · μ X_ρ`, and
`0 < μ X_ρ < ∞`.
