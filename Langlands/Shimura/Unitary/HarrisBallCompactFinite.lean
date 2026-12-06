import Langlands.Shimura.Unitary.HarrisBallUnitaryPolynomial
import Langlands.Shimura.Unitary.HarrisBallFiniteVectors

/-! # The compact-finite vectors of the norm-one polynomial action -/

noncomputable section

open MeasureTheory Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [DecidableEq I] {d : I}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (W : BallSectionWeight r F) (τ : BallLeviAction r F) (hτ : τ.IsRegular)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))

local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "P" => ballPolynomialSpace W
local notation "E" => ballPolynomialDomain W

/-- Restriction of the weighted polynomial action to the compact subgroup. -/
abbrev ballUnitaryCompactAction : K →* (P →L[ℂ] P) :=
  (ballUnitaryPolynomialAction W τ hτ hW).comp (Subgroup.subtype K)

local notation "α" => ballUnitaryCompactAction W τ hτ hW (d := d)

theorem exists_ballUnitaryCompactPhase [FiniteDimensional ℂ F] [Nontrivial F]
    (hirr : τ.IsIrreducibleOnStabilizer) :
    ∃ (k : K) (u η : ℂ), ‖u‖ = 1 ∧ ballUnitaryCompactMatrix k = ballPhaseMatrix r u ∧
      τ.toFun (ballPhaseMatrix r u) = η • 1 ∧ Function.Injective (fun n : ℕ => u ^ n) ∧ η ≠ 0 := by
  obtain ⟨u, hu, hpow⟩ := exists_unit_phase_injective_pow
  obtain ⟨η, hη, hscalar⟩ := τ.exists_scalar_phase hirr hu
  obtain ⟨k, hk⟩ : ballPhaseMatrix r u ∈ Set.range (ballUnitaryCompactMatrix (d := d)) := by
    rw [range_ballUnitaryCompactMatrix]
    exact ballPhaseMatrix_mem_ballStabilizerSet hu
  refine ⟨k, u, η, hu, hk, hscalar, hpow, norm_ne_zero_iff.mp ?_⟩
  rw [hη]
  exact one_ne_zero

/-- The compact-finite vectors are the algebraic sum of the homogeneous degrees. -/
theorem continuousFinite_ballUnitaryCompactAction [FiniteDimensional ℂ F] [Nontrivial F]
    (hirr : τ.IsIrreducibleOnStabilizer) :
    (continuousFinite α).toSubmodule = ⨆ n, ballPolynomialDegree W n := by
  obtain ⟨k, u, η, hu, hk, hscalar, hpow, hη⟩ := exists_ballUnitaryCompactPhase (d := d) τ hirr
  exact continuousFinite_ballPolynomialAction W τ hτ hW ballUnitaryCompactMatrix
    ballUnitaryCompactMatrix_mem hu hk hscalar hpow hη

theorem ballPolynomialDomain_le_ballPolynomialSpace : E ≤ P :=
  iSup_le (ballHomogeneousDegree_le_ballPolynomialSpace W)

theorem continuousFinite_ballUnitaryCompactAction_eq_comap [FiniteDimensional ℂ F] [Nontrivial F]
    (hirr : τ.IsIrreducibleOnStabilizer) :
    (continuousFinite α).toSubmodule = (ballPolynomialDomain W).comap (ballPolynomialSpace W).subtype := by
  rw [continuousFinite_ballUnitaryCompactAction W τ hτ hW hirr]
  have hmap : (⨆ n, ballPolynomialDegree W n).map (ballPolynomialSpace W).subtype = E := by
    rw [Submodule.map_iSup]
    simp only [map_ballPolynomialDegree, ballPolynomialDomain]
  rw [← hmap, Submodule.comap_map_eq_of_injective (Submodule.subtype_injective _)]

/-- Identifies compact-finite vectors with weighted polynomials in the ambient `L²` space. -/
def ballUnitaryCompactFiniteEquiv [FiniteDimensional ℂ F] [Nontrivial F]
    (hirr : τ.IsIrreducibleOnStabilizer) : (continuousFinite α).toSubmodule ≃ₗ[ℂ] E :=
  (LinearEquiv.ofEq _ _ (continuousFinite_ballUnitaryCompactAction_eq_comap W τ hτ hW hirr)).trans
    (Submodule.comapSubtypeEquivOfLe (ballPolynomialDomain_le_ballPolynomialSpace W))

theorem coe_ballUnitaryCompactFiniteEquiv [FiniteDimensional ℂ F] [Nontrivial F]
    (hirr : τ.IsIrreducibleOnStabilizer) (v : (continuousFinite α).toSubmodule) :
    (ballUnitaryCompactFiniteEquiv W τ hτ hW hirr v : Lp F 2 (ballMeasure r)) = v.val.val :=
  rfl

end Langlands.Shimura
