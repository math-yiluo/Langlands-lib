# Simple steps with a group-valued retraction

This module, in the namespace `Langlands.BaseChange.Unitary.PrincipalSeries.BorelData`, proves
the group-theoretic part of the rank-one reduction of Casselman, *The unramified principal
series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), §3, for a
simple reflection whose root group need not be commutative.

## Setting

`B : BorelData G` is Borel data on a topological group `G` (Borel subgroup with radical `U`,
opposite radical, level subgroup `K`), and `s : B.WeylRepresentative`. The intertwining radical
of `s` is `U_s = U ∩ s Ū s⁻¹` (`B.intertwiningRadical s`), and `N = U ∩ s U s⁻¹` is
`B.stepComplement s`. The section variables are a map `ρ : G → G` with

* `hρU`: `ρ(u) ∈ U_s` for `u ∈ U`;
* `hρid`: `ρ(x) = x` for `x ∈ U_s`;
* `hρmul`: `ρ(u v) = ρ(u) ρ(v)` for `u, v ∈ U`;
* `hρker`: for `u ∈ U`, `ρ(u) = 1` if and only if `s⁻¹ u s ∈ U`.

So `ρ` restricts to a retraction of `U` onto `U_s` that is a homomorphism on `U` with kernel
`N`. For a multipliable root `α` the group `U_s = U_α U_{2α}` is a Heisenberg group, and `ρ` is
the projection onto it. The module `PrincipalSeriesReducedStep` treats a coordinate `κ : G → L`
with values in an additive group, which is the case `ρ = e ∘ κ` for a parametrisation `e`.

## Results

* `retraction_one`, `retraction_inv`: `ρ(1) = 1` and `ρ(u⁻¹) = ρ(u)⁻¹` for `u ∈ U`.
* `mul_retraction_inv_mem_stepComplement`: `u ρ(u)⁻¹ ∈ N` for `u ∈ U`.
* `exists_stepComplement_mul_of_retraction`: every `u ∈ U` is `v c` with `v ∈ N` and
  `c ∈ U_s`, namely `v = u ρ(u)⁻¹` and `c = ρ(u)`.
* `conj_mem_of_stepComplement_of_retraction`: `s⁻¹ (x v x⁻¹) s ∈ U` for `x ∈ U_s` and `v ∈ N`.
  Proof: `ρ(x v x⁻¹) = ρ(x) ρ(v) ρ(x)⁻¹ = 1` since `ρ(v) = 1`, then `hρker`.

  These two statements are the hypotheses on `N` of `hasSphericalIntegral_of_covariant`
  (module `PrincipalSeriesIntertwiningCovariance`).
* `retraction_conj_mul`: if `s y s⁻¹ ∈ U`, `y ∈ U` and `c ∈ U`, then `ρ(s y s⁻¹ c) = ρ(c)`.
* `stepProductEquivOfRetraction` (needs `[IsTopologicalGroup G]` and `Continuous ρ`): for Weyl
  representatives `n`, `n'` with `n = s n'` (as elements), `n⁻¹ U_s n ⊆ Ū` (`hsub`) and
  `s U_{n'} s⁻¹ ⊆ U` (`hsub'`), the map `(y, c) ↦ s y s⁻¹ c` is a homeomorphism
  `U_{n'} × U_s ≃ₜ U_n`. Its inverse is `x ↦ (s⁻¹ x ρ(x)⁻¹ s, ρ(x))`.
  `stepProductEquivOfRetraction_apply` records the formula, by `rfl`.
* `stepProductEquivOfRetraction_mem_level`: if moreover `ρ(U ∩ K) ⊆ K`, then
  `s y s⁻¹ c ∈ K` if and only if `y ∈ K` and `c ∈ K`. Proof: `s ∈ K`. If the product lies in
  `K`, then `ρ` of it is `c` (`retraction_conj_mul`, `hρid`), so `c ∈ K`, and then `y ∈ K`.

These generalise `stepProductEquiv` and its compatibility with `K` in the module
`PrincipalSeriesReducedStep` from additive coordinates to group-valued retractions.
