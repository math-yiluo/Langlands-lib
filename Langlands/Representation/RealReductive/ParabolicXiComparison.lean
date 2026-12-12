import Langlands.Representation.RealReductive.ParabolicLengthBounds
import Langlands.Representation.RealReductive.CartanFullLevi
import Langlands.Representation.RealReductive.ParabolicZeroLeviSlice

/-! # Comparison of spherical functions on the Levi zero group -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology Pointwise

namespace Langlands.RealReductive

open RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

namespace ParabolicPair
open XiLocalization

variable (P : ParabolicPair R) (dM : P.zeroLevi.IwasawaCoordinates)
  (dL : P.leviGroup.IwasawaCoordinates)

local notation "M" => P.zeroLeviSubgroup

/-- A polynomial loss suffices even for unrelated choices of coordinates. -/
theorem exists_weight_le_leviXi : ∃ t C : ℝ, 0 ≤ t ∧ 0 ≤ C ∧ ∀ m : P.leviGroup.zeroGroup,
    weight dM t (P.leviZeroGroupEquiv m) ≤ C * sphericalXi dL m := by
  let := R.t2Space
  let := P.zeroLevi.locallyCompactSpace
  let := P.zeroLevi.secondCountableTopology
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  let : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  let : MeasurableSpace P.leviGroup.zeroGroup := borel _
  let : BorelSpace P.leviGroup.zeroGroup := ⟨rfl⟩
  let μ : Measure M := haar
  let : IsMulRightInvariant μ := P.zeroLevi.isMulRightInvariant_haar μ
  let e := P.zeroLeviZeroGroupEquiv.symm
  let l := P.leviZeroGroupEquiv.symm
  let π := Subgroup.inclusion (show M ≤ P.leviSubgroup from fun _ h => h.1)
  have hπ : Continuous π := continuous_subtype_val.subtype_mk _
  obtain ⟨a, ha⟩ := P.zeroLevi.xiSquareWeightIntegrable dM (μ.map e) (e.isHaarMeasure_map μ)
  obtain ⟨b, hb⟩ := P.leviGroup.xiSquareWeightIntegrable dL (μ.map l) (l.isHaarMeasure_map μ)
  let t := max 0 (max a b)
  have ht : 0 ≤ t := le_max_left ..
  let F (x : M) := ENNReal.ofReal (weight dM t x)
  have hi : (∫⁻ x, F x * ENNReal.ofReal (sphericalXi dL (π x)) ∂μ) ≠ ⊤ := by
    simp only [F, ← ENNReal.ofReal_mul (weight_pos dM t _).le]
    refine mixed μ (f := sphericalXi dM) (g := fun x => sphericalXi dL (π x))
      (l := fun x => (1 + P.zeroLevi.cartanLength x) ^ (-t))
      (fun x => Real.rpow_nonneg (base_pos (R := P.zeroLevi) x).le _) ?_ ?_
    · exact (ha t ((le_max_left ..).trans (le_max_right ..))).comp_measurable e.continuous.measurable
    · have hlen : ∀ x : M, P.zeroLevi.cartanLength x = P.leviGroup.cartanLength (π x) := by
        intro x
        rw [P.length_zeroLevi, P.length_levi]
        rfl
      simp only [hlen]
      exact (hb t ((le_max_right ..).trans (le_max_right ..))).comp_measurable l.continuous.measurable
  have hk : ∀ k : P.leviGroup.maximalCompact, ∃ b : M, π b = k ∧ ∀ x, F (x * b) = F x := by
    intro k
    let b := P.leviZeroGroupEquiv ⟨k, P.leviGroup.maximalCompact_le_zeroGroup k.property⟩
    have hk : b ∈ P.zeroLevi.maximalCompact := by
      rw [P.zeroLevi_maximalCompact]
      exact (congrArg (fun S : Subgroup P.leviSubgroup => (k : P.leviSubgroup) ∈ S)
        P.leviGroup_maximalCompact).mp k.property
    exact ⟨b,rfl,fun x => congrArg ENNReal.ofReal (weight_right dM t x ⟨b,hk⟩)⟩
  have hc : ∀ S : Set M, IsCompact S → ∃ C : ℝ, 0 < C ∧
      ∀ b ∈ S, ∀ x, F x ≤ ENNReal.ofReal C * F (b * x) := by
    intro S hS
    obtain ⟨C,hC,h⟩ := weight_compare dM t ht hS
    refine ⟨C,hC,fun b hb x => ?_⟩
    simpa only [F, ENNReal.ofReal_mul hC.le] using ENNReal.ofReal_le_ofReal (h b hb x)
  obtain ⟨C,hC,h⟩ := spherical μ dL π hπ F (weight_cont dM t).measurable.ennreal_ofReal hk hc hi
  exact ⟨t,C,ht,hC,fun m => (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC
    (sphericalXi_pos dL m).le)).mp (h (P.leviZeroGroupEquiv m))⟩

end ParabolicPair
end Langlands.RealReductive
