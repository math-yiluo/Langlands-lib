import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.RealReductive.SplitComponent
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Tempered representations and discrete series by `L^p` coefficients on `⁰G`

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`, a Hilbert representation
`π : HilbertRepresentation G` and a measure `μ` on `⁰G = R.zeroGroup` (with its Borel
σ-algebra), this module defines:

* `IsUnitaryOnZeroGroup R π`: every `π(g)` with `g ∈ ⁰G` preserves the inner product;
* `HasLpCoefficients R π μ p`: for all `v, w` in the `K`-finite vectors
  `Langlands.Archimedean.kFiniteVectors` of `π` for `K = R.maximalCompact`, the coefficient
  `g ↦ ⟪v, π(g) w⟫` on `⁰G` lies in `L^p(μ)`;
* `IsTempered R π μ`: unitary on `⁰G` with coefficients in `L^p` for every real `p > 2`
  (Knapp 1986, §VII.11, printed p. 198, property (1); Theorem 8.53 (a), printed p. 260);
* `IsDiscreteSeries R π μ`: unitary on `⁰G` with coefficients in `L²`, the form on `⁰G` of
  square integrability modulo the centre (Borel–Wallach 2000, 0.2.8, printed p. 4; Wallach
  1988, 1.8.2, printed p. 39; Knapp 1986, Theorem 8.51, printed p. 258).

The coefficients of a representation unitary on `⁰G` are continuous and bounded by
`‖v‖ ‖w‖` (`continuous_coefficient`, `IsUnitaryOnZeroGroup.norm_coefficient_le`), so
`L²` coefficients are in `L^p` for every `p ≥ 2` (`HasLpCoefficients.of_two`), and a
discrete series representation in this sense is tempered (`isTempered_of_isDiscreteSeries`).
Irreducibility and admissibility are not part of the definitions.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- On a set where `|f| ≤ b`, the bound `|f|^p ≤ b^(p-2) |f|²` puts a function of `L²`
in `L^p` for every real `p ≥ 2`. -/
private theorem memLp_ofReal_of_memLp_two_of_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (h₂ : MemLp f 2 μ) (b : ℝ) (hb : ∀ x, ‖f x‖ ≤ b) {p : ℝ}
    (hp : 2 ≤ p) : MemLp f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have h₂int : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) < ∞ := by
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) h₂.eLpNorm_lt_top
  let c := (ENNReal.ofReal b) ^ (p - 2)
  have hp₂ : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hc : c < ∞ := ENNReal.rpow_lt_top_of_nonneg hp₂ ENNReal.ofReal_ne_top
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top h₂.aestronglyMeasurable).mpr ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  calc
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ≤ ∫⁻ x, c * ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
      apply lintegral_mono
      intro x
      have hx : ‖f x‖ₑ ≤ ENNReal.ofReal b := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hb x)
      calc
        ‖f x‖ₑ ^ p = ‖f x‖ₑ ^ (p - 2) * ‖f x‖ₑ ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg (p - 2) 2 hp₂ (by norm_num), sub_add_cancel]
        _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hx hp₂) le_rfl
    _ < ∞ := by
      rw [lintegral_const_mul' c _ hc.ne]
      exact ENNReal.mul_lt_top hc h₂int

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v, w} G)

/-! ## Unitarity on `⁰G` -/

/-- **Unitarity on `⁰G`**: for every `g ∈ R.zeroGroup` the operator `π(g)` preserves the inner
product of the Hilbert space. Twists by positive characters of `G` that are trivial on `⁰G`
keep this property. -/
def IsUnitaryOnZeroGroup : Prop :=
  ∀ (g : R.zeroGroup) (x y : π.Space), ⟪π.action (g : G) x, π.action (g : G) y⟫_ℂ = ⟪x, y⟫_ℂ

/-- The coefficient `g ↦ ⟪v, π(g) w⟫` is continuous on `⁰G`, by joint continuity of the
action. -/
theorem continuous_coefficient (v w : π.Space) :
    Continuous fun g : R.zeroGroup => ⟪v, π.action (g : G) w⟫_ℂ :=
  continuous_const.inner
    (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))

namespace IsUnitaryOnZeroGroup

variable {R π}

/-- An operator `π(g)` with `g ∈ ⁰G` preserves norms. -/
theorem norm_action (h : IsUnitaryOnZeroGroup R π) (g : R.zeroGroup) (x : π.Space) :
    ‖π.action (g : G) x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h g x x, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- The coefficients on `⁰G` are bounded by `‖v‖ ‖w‖`. -/
theorem norm_coefficient_le (h : IsUnitaryOnZeroGroup R π) (g : R.zeroGroup)
    (v w : π.Space) : ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ ‖v‖ * ‖w‖ :=
  calc
    ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ ‖v‖ * ‖π.action (g : G) w‖ := norm_inner_le_norm _ _
    _ = ‖v‖ * ‖w‖ := by rw [h.norm_action]

end IsUnitaryOnZeroGroup

/-! ## `L^p` coefficients, tempered representations and discrete series -/

section Coefficients

variable [MeasurableSpace R.zeroGroup]

/-- **`L^p` coefficients of `K`-finite vectors on `⁰G`**: for all `v` and `w` in the
`K`-finite vectors of `π`, `K = R.maximalCompact`, the coefficient `g ↦ ⟪v, π(g) w⟫` on
`R.zeroGroup` lies in `L^p(μ)`. The measurable structure on `R.zeroGroup` is its Borel
σ-algebra. -/
@[nolint unusedArguments]
def HasLpCoefficients [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup) (p : ℝ≥0∞) : Prop :=
  ∀ v ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact,
    ∀ w ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact,
      MemLp (fun g : R.zeroGroup => ⟪v, π.action (g : G) w⟫_ℂ) p μ

/-- **Tempered**, in the `L^{2+ε}` form (Knapp 1986, §VII.11, printed p. 198, property (1),
and Theorem 8.53 (a), printed p. 260, with `⁰G` in place of `G`): `π` is unitary on `⁰G` and
the coefficients of its `K`-finite vectors lie in `L^p(⁰G)` for every real `p > 2`, that is in
`L^{2+ε}` for every `ε > 0`. -/
def IsTempered [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup) : Prop :=
  IsUnitaryOnZeroGroup R π ∧ ∀ p : ℝ, 2 < p → HasLpCoefficients R π μ (ENNReal.ofReal p)

/-- **Discrete series**, in the form square integrable on `⁰G` (compare Borel–Wallach 2000,
0.2.8, printed p. 4, square integrable modulo the centre; Wallach 1988, 1.8.2, printed p. 39;
Knapp 1986, Theorem 8.51, printed p. 258, for `K`-finite coefficients): `π` is unitary on
`⁰G` and the coefficients of its `K`-finite vectors lie in `L²(⁰G)`. Irreducibility is not
required. -/
def IsDiscreteSeries [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup) : Prop :=
  IsUnitaryOnZeroGroup R π ∧ HasLpCoefficients R π μ 2

variable {R π} [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup}

/-- For a representation unitary on `⁰G`, `L²` coefficients are `L^p` coefficients for every
real `p ≥ 2`: they are bounded by `‖v‖ ‖w‖`, and `L² ∩ L^∞ ⊆ L^p`. -/
theorem HasLpCoefficients.of_two (hU : IsUnitaryOnZeroGroup R π)
    (h₂ : HasLpCoefficients R π μ 2) {p : ℝ} (hp : 2 ≤ p) :
    HasLpCoefficients R π μ (ENNReal.ofReal p) :=
  fun v hv w hw => memLp_ofReal_of_memLp_two_of_norm_le (h₂ v hv w hw) (‖v‖ * ‖w‖)
    (fun g => hU.norm_coefficient_le g v w) hp

/-- **Discrete series are tempered**: square integrable coefficients bounded by `‖v‖ ‖w‖` are
in `L^p` for every `p > 2`. -/
theorem isTempered_of_isDiscreteSeries (h : IsDiscreteSeries R π μ) : IsTempered R π μ :=
  ⟨h.1, fun _ hp => h.2.of_two h.1 hp.le⟩

end Coefficients

end Langlands.RealReductive
