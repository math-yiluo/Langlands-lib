# The reduced rank-one spherical intertwining integral

Let `B` be Borel data `(M, U, P)` with level `K` of a locally compact nonarchimedean group `G`,
satisfying the Iwasawa condition `hB : B.IsIwasawa`, and let `s` be a Weyl representative with
intertwining radical `U_s` and its measure `radicalHaar s` (`U_s ∩ K` has volume one). Let `L`
be a nonarchimedean local field with residue cardinality `q_L`, valuation ring `O_L` and
valuation `ord = FML.ord L`, and let `e : L ≃ₜ U_s` be a homeomorphism with
`e(a + b) = e(a) e(b)` and `e(a) ∈ K ↔ a ∈ O_L`. This is the shape of a rank-one step of
Casselman's computation for a reduced root: the root group is a copy of the additive group of
the field of definition of the root (Casselman, *The unramified principal series of p-adic
groups I. The spherical function*, Compositio Math. 40 (1980), §3).

The rank-one hypothesis on the spherical function `φ_χ` is the shell condition

`hval`: `φ_χ(s⁻¹ e(a)) = q_L^{-k} z^k` whenever `ord a = -k < 0`,

for a complex number `z` with `‖z‖ < 1`. On `O_L` the value is `1`, since `s⁻¹ e(a) ∈ K`
there and `φ_χ` is right `K`-invariant with `φ_χ(1) = 1`; this is proved, not assumed.

## Statements

* `BorelData.isAddHaarMeasure_map_symm`: the pushforward of a Haar measure on a subgroup `H`
  along the inverse of a homeomorphism `e : L ≃ₜ H` with `e(a + b) = e(a) e(b)` is an additive
  Haar measure on `L`.
* `IsIwasawa.rankOneReduced_integral`: under `hval`, `x ↦ φ_χ(s⁻¹ x)` is integrable on `U_s`
  and

  `∫_{U_s} φ_χ(s⁻¹ x) dx = (1 - q_L⁻¹ z) / (1 - z)`.

* `IsIwasawa.rankOneReduced_shell_abs`: `hval` for `χ` and `z` implies `hval` for `|χ|` and
  `‖z‖`, since `φ_{|χ|} = |φ_χ|` (`sphericalCharacter_abs`, `iwasawaFunction_absHom`).
* `IsIwasawa.hasSphericalIntegral_rankOneReduced`: under the covariance hypotheses of
  `hasSphericalIntegral_of_covariant` (the torus normalizes the opposite unipotent subgroup;
  the modulus identity `δ_B^{1/2}(s⁻¹ m s) δ_{U_s}(m) = δ_B^{1/2}(m)`; `U = N U_s` with
  `s⁻¹ (x N x⁻¹) s ⊆ U` for `x ∈ U_s`; `U_s` unimodular) and `hval`,

  `HasSphericalIntegral s χ ((1 - q_L⁻¹ z) / (1 - z))`,

  that is, `∫_{U_s} φ_χ(s⁻¹ x g) dx = (1 - q_L⁻¹ z) / (1 - z) · φ_{sχ}(g)` for all `g`, with
  absolute convergence. This is Casselman's factor `c_α(χ) = (1 - q^{-1} z) / (1 - z)` for a
  reduced root.
* `IsIwasawa.hasSphericalIntegral_rankOneReduced_abs`: the same for `|χ|`, with constant
  `(1 - q_L⁻¹ ‖z‖) / (1 - ‖z‖)`. This supplies the absolute-value hypotheses of the
  factorization `hasSphericalIntegral_mul`.

## Proof of the integral

Transport `radicalHaar s` to `L` along `e⁻¹`. The result `ν` is an additive Haar measure
(`isAddHaarMeasure_map_symm`), and `ν(O_L) = 1` because `e⁻¹` carries `U_s ∩ K` onto `O_L`
(`levelHaarOn_level`). The integrand `φ(a) = φ_χ(s⁻¹ e(a))` is `1` on `O_L` (right
`K`-invariance: `iwasawaFunction_mul_level`, `iwasawaFunction_one`) and `q_L^{-k} z^k` on the
shell `ord a = -k`. The shell summation `KazhdanPatterson.integral_eq_of_shell`, applied with
the uniformizer of `L` (`LocalField.ord_uniformizer`), with period `1`, and with
`GeneralLinear.PositiveSpherical.residueUnit L = q_L`, gives

`∫ φ dν = ν(O_L) · (1 - q_L⁻¹ z) / (1 - z) = (1 - q_L⁻¹ z) / (1 - z)`.

This value is nonzero: `‖q_L⁻¹ z‖ < 1` and `z ≠ 1`. A function with nonzero Bochner integral is
integrable (`Integrable.of_integral_ne_zero`). Integrability and the integral transfer back to
`U_s` along the measurable embedding `e` (`MeasurableEmbedding.integrable_map_iff`,
`MeasurableEmbedding.integral_map`).

`hasSphericalIntegral_rankOneReduced` then applies `hasSphericalIntegral_of_covariant` with the
integrability at `g = 1`, and rewrites the constant with the computed value.
