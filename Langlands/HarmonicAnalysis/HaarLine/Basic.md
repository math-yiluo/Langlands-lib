# The complex line of Haar measures

This module constructs, for a locally compact group `H`, the complex line `Mes H` of Haar
measures, its dual line, the coordinate isomorphisms attached to Haar measures and the
transition law between two choices. It then tensors tests and distributions with these
lines and shows that the invariant pairing of a distribution with a test is computed in the
coordinates of any Haar measure, the coordinate factors cancelling.

All declarations are in `Langlands.HarmonicAnalysis.HaarLine`.

## Source

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016),
I.2.4 (p. 35): for a reductive group `G` over a local field `F`, `Mes(G(F))` is "la droite
complexe portée par une mesure de Haar sur `G(F)`", introduced so that transfer, which
depends on the choice of Haar measures, becomes a choice-free linear map
`I(G̃(F), ω) ⊗ Mes(G(F)) → SI(G̃'(F)) ⊗ Mes(G'(F))`. In V.1.3 (pp. 474–475) weighted orbital
integrals `I(γ, f)` are defined for `γ ∈ D_orb(M̃(R)) ⊗ Mes(M(R))^*` and
`f ∈ C_c^∞(G̃(R)) ⊗ Mes(G(R))`: distributions carry the dual line and tests the line. The
source treats `Mes(G(F))` as the line spanned by a Haar measure without fixing a
realization; the realization below, and the general setting of a locally compact group, are
this module's.

## Realization

`H` is a group with a topology, a measurable space and a Borel σ-algebra
(`[IsTopologicalGroup H] [BorelSpace H]`); local compactness (`[LocallyCompactSpace H]`) is
assumed from the coordinate isomorphisms on. No second countability is required.
"Haar measure" means a left Haar measure (`Measure.IsHaarMeasure`).

- `integralFunctional H μ : C_c(H, ℂ) →ₗ[ℂ] ℂ` is `f ↦ ∫ f dμ`, for a measure finite on
  compact sets.
- **`Mes H`** is the complex span, inside the algebraic dual `C_c(H, ℂ) →ₗ[ℂ] ℂ`, of the
  integration functionals of all Haar measures on `H`. It is a `Submodule ℂ` of that dual,
  hence a complex vector space.
- **`vec H μ : Mes H`** is the integration functional of the Haar measure `μ`.

Two Haar measures differ by a positive real factor; Mathlib's `haarScalarFactor μ' μ` is that
factor, written `c(μ', μ)` below, and Mathlib proves
`∫ f dμ' = c(μ', μ) ∫ f dμ` for real-valued compactly supported continuous `f`.

## Results

**Change of Haar measure for a test.** `integral_eq_haarScalarFactor_mul`: for `μ` Haar and
`μ'` left invariant and finite on compact sets, `∫ f dμ' = c(μ', μ) * ∫ f dμ` for every
`f ∈ C_c(H, ℂ)` (the complex case of the Mathlib result, by real and imaginary parts).
Consequently `integralFunctional_eq_smul`. `exists_integral_ne_zero`: a Haar measure on a
locally compact group integrates some `f ∈ C_c(H, ℂ)` to a nonzero number.

**Vectors and their transition law.**

- `vec_eq_smul H μ' μ : vec H μ' = c(μ', μ) • vec H μ`.
- `vec_nnreal_smul`: `vec H (c • μ) = c • vec H μ` for a nonzero `c : ℝ≥0`.
- `exists_smul_vec_eq`: every element of `Mes H` is a complex multiple of `vec H μ`.
- `vec_ne_zero`: `vec H μ ≠ 0` (locally compact `H`).

**Coordinates.** `coord H μ : Mes H ≃ₗ[ℂ] ℂ` sends `c • vec H μ` to `c`; it is built by
`spanCoord`, the coordinate of a complex vector space spanned by a nonzero vector. Lemmas:
`coord_vec_self`, `coord_smul_vec`, `coord_symm_apply`, `coord_smul_vec_self`, and

- `coord_vec : coord H μ (vec H μ') = c(μ', μ)`,
- **transition law** `coord_eq_mul : coord H μ x = c(μ', μ) * coord H μ' x`,
- **one-dimensionality** `finrank_mes : finrank ℂ (Mes H) = 1`.

**The dual line.** `Dual H` is `Module.Dual ℂ (Mes H)`.

- `dualVec H μ` is the functional `coord H μ`; `dualVec_vec_self`, `dualVec_ne_zero`.
- `dual_apply_eq : l x = coord H μ x * l (vec H μ)`.
- `dualCoord H μ : Dual H ≃ₗ[ℂ] ℂ` with `dualCoord_apply : dualCoord H μ l = l (vec H μ)`.
- Transition laws `smul_dualVec_eq : c(μ', μ) • dualVec H μ' = dualVec H μ`,
  `dualVec_eq_inv_smul : dualVec H μ' = c(μ', μ)⁻¹ • dualVec H μ`, and
  `dualCoord_eq_mul : dualCoord H μ' l = c(μ', μ) * dualCoord H μ l`.
- `finrank_dual : finrank ℂ (Dual H) = 1`; `haarScalarFactor_ne_zero`.
- **Evaluation** `eval H : Dual H ⊗ Mes H →ₗ[ℂ] ℂ` (Mathlib's `contractLeft`), with
  `eval_tmul : eval H (l ⊗ₜ x) = l x` and
  `eval_tmul_eq_mul : eval H (l ⊗ₜ x) = dualCoord H μ l * coord H μ x`.

**Tests and distributions with values in the lines.** For complex vector spaces `V` (tests)
and `D` (distributions):

- `testCoord H V μ : V ⊗ Mes H ≃ₗ[ℂ] V`, `f ⊗ x ↦ coord H μ x • f`, with inverse
  `f ↦ f ⊗ vec H μ` (`testCoord_symm_apply`) and transition law
  `testCoord_eq_smul : testCoord H V μ y = c(μ', μ) • testCoord H V μ' y`.
- `distCoord H D μ : D ⊗ Dual H ≃ₗ[ℂ] D`, `d ⊗ l ↦ l (vec H μ) • d`, with inverse
  `d ↦ d ⊗ dualVec H μ` (`distCoord_symm_apply`) and transition law
  `distCoord_eq_smul : distCoord H D μ' x = c(μ', μ) • distCoord H D μ x`.

**Coordinate cancellation in the invariant pairing.** A bilinear pairing
`P : D →ₗ[ℂ] V →ₗ[ℂ] ℂ` gives `pairing H P : (D ⊗ Dual H) → (V ⊗ Mes H) → ℂ`,
`(d ⊗ l, f ⊗ x) ↦ P d f * l x` (`pairing_tmul_tmul`), defined without a Haar measure.

- `pairing_eq_coord : pairing H P x y = P (distCoord H D μ x) (testCoord H V μ y)` for every
  Haar measure `μ`;
- `pairing_coord_eq`: the right side is the same for any two Haar measures. Changing `μ` to
  `μ'` multiplies the distribution coordinate by `c(μ', μ)` and the test coordinate by
  `c(μ', μ)⁻¹`, and the factors cancel.

**Integration of tests.** `integrate H : C_c(H, ℂ) ⊗ Mes H →ₗ[ℂ] ℂ`, `f ⊗ x ↦ x f`, is
defined without a Haar measure; `integrate_tmul_vec : integrate H (f ⊗ vec H μ) = ∫ f dμ`,
and `integrate_eq : integrate H y = ∫ (testCoord H _ μ y) dμ` for every Haar measure `μ`.
`tmul_vec_eq_smul : f ⊗ vec H μ' = c(μ', μ) • (f ⊗ vec H μ)`.

## Scope

The coordinates and the transition law are stated for left Haar measures. The factor
`c(μ', μ)` is the positive real `haarScalarFactor μ' μ`, coerced to `ℂ`. The pairing and
integration statements are algebraic consequences of the transition laws and hold for any
complex vector spaces of tests and distributions; no topology on them is involved.
