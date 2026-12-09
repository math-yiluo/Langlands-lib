import Langlands.Shimura.Unitary.HarrisBallSphericalDecay

/-! # Bounds for the Harris spherical weight under compact multiplication -/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [DecidableEq I] {d : I}

local notation "S" => HarrisBallBoundary (r + 1)
local notation "G" => HarrisUnitaryGroup (r + 2) I d
local notation "σ" => harrisBallBoundaryProbability r

/-- For multipliers in a fixed compact set, the weight at a product is bounded by
a constant times the weight at the other factor, for either order of the product. -/
def HarrisBallSphericalCompactBoundsStatement [Fintype I] : Prop :=
  ∀ (s : ℝ) (L : Set G), IsCompact L →
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ h ∈ L, ∀ g : G,
      harrisBallSphericalWeight s (h * g) ≤ B * harrisBallSphericalWeight s g ∧
      harrisBallSphericalWeight s (g * h) ≤ B * harrisBallSphericalWeight s g

set_option maxHeartbeats 400000 in
open private continuous_harrisBallBoundaryPower_fixed from Langlands.Shimura.Unitary.HarrisBallSphericalWeight in
theorem harrisBallSphericalCompactBounds [Fintype I] :
    HarrisBallSphericalCompactBoundsStatement (r := r) (I := I) (d := d) := by
  intro s L hL
  have hS : IsCompact (univ : Set S) := by
    let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    exact isCompact_univ
  have hLi : IsCompact (L ∪ Inv.inv '' L) := hL.union (hL.image continuous_inv)
  let F (p : G × S) := harrisBallBoundaryPower s p.1 p.2
  have hF : Continuous F := continuous_harrisBallBoundaryPower (r := r) (d := d) s
  obtain ⟨b, hb⟩ := ((hLi.prod hS).image hF).bddAbove
  let B := ENNReal.ofReal b
  have hB (h : G) (hh : h ∈ L ∪ Inv.inv '' L) (z : S) :
      ENNReal.ofReal (F (h, z)) ≤ B := by
    have hmem : F (h, z) ∈ F '' ((L ∪ Inv.inv '' L) ×ˢ (univ : Set S)) :=
      ⟨(h, z), ⟨hh, mem_univ z⟩, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hb hmem)
  have hleft (h : G) (hh : h ∈ L ∪ Inv.inv '' L) (g : G) :
      harrisBallSphericalWeight s (h * g) ≤ B * harrisBallSphericalWeight s g := by
    simp only [harrisBallSphericalWeight_eq_lintegral, harrisBallBoundaryPower_mul]
    have hmeas : Measurable (fun z : S => ENNReal.ofReal (F (g, z))) :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_harrisBallBoundaryPower_fixed s g).measurable
    rw [← lintegral_const_mul _ hmeas]
    refine lintegral_mono fun z => ?_
    rw [ENNReal.ofReal_mul (harrisBallBoundaryPower_pos s h _).le]
    exact mul_le_mul' (hB h hh (harrisBallBoundaryAct g z)) le_rfl
  refine ⟨B, ENNReal.ofReal_lt_top, fun h hh g => ⟨hleft h (Or.inl hh) g, ?_⟩⟩
  calc
    _ = harrisBallSphericalWeight s (h⁻¹ * g⁻¹) := by
      rw [← mul_inv_rev, harrisBallSphericalWeight_inv]
    _ ≤ B * harrisBallSphericalWeight s g⁻¹ := hleft h⁻¹ (Or.inr ⟨h, hh, rfl⟩) g⁻¹
    _ = _ := by rw [harrisBallSphericalWeight_inv]

end Langlands.Shimura
