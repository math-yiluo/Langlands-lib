import Langlands.Analysis.Local.HaarInversionDensityProof
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.InductionRepresentation
import Langlands.Representation.RealReductive.SplitComponentProductProof
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-! # The compact subgroup and Haar measure on the zero group -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v z

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The maximal compact subgroup, identified with its copy inside the zero group. -/
def maximalCompactZeroGroupEquiv :
    R.maximalCompact ≃ₜ* R.maximalCompact.subgroupOf R.zeroGroup :=
  (Subgroup.subgroupOfContinuousMulEquivOfLe R.maximalCompact_le_zeroGroup).symm

@[simp] theorem coe_maximalCompactZeroGroupEquiv (k : R.maximalCompact) :
    (((R.maximalCompactZeroGroupEquiv k : R.maximalCompact.subgroupOf R.zeroGroup) :
      R.zeroGroup) : G) = (k : G) :=
  rfl

theorem locallyCompactSpace_zeroGroup : LocallyCompactSpace R.zeroGroup := by
  let := R.locallyCompactSpace
  exact R.isClosed_zeroGroup.locallyCompactSpace

theorem secondCountableTopology_zeroGroup : SecondCountableTopology R.zeroGroup := by
  let := R.secondCountableTopology
  exact TopologicalSpace.Subtype.secondCountableTopology (R.zeroGroup : Set G)

/-- Continuous real characters of the zero group have absolute value \(1\) for inner-type
groups, by extending them trivially over the central split component. -/
theorem abs_character_zeroGroup (hR : R.IsInnerType) (χ : R.zeroGroup →* ℝˣ)
    (hχ : Continuous χ) (g : R.zeroGroup) : |(χ g : ℝ)| = 1 := by
  obtain ⟨e, he⟩ := ((splitComponentProduct 𝔸 G R).2.2 hR).1.2
  let χG : G →* ℝˣ :=
    χ.comp ((MonoidHom.fst R.zeroGroup R.splitComponent).comp e.symm.toMonoidHom)
  have hχG : Continuous χG := hχ.comp (continuous_fst.comp e.symm.continuous)
  have hg : e (g, 1) = (g : G) := by simp [he]
  have hval : χG (g : G) = χ g := by
    change χ (e.symm (g : G)).1 = χ g
    rw [← hg, e.symm_apply_apply]
  simpa only [hval] using (R.mem_zeroGroup_iff_abs.mp g.property χG hχG)

private def realModularCharacter (H : Type z) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] : H →* ℝˣ :=
  (show H →* ℝ from
    { toFun := fun g => (modularCharacter g : ℝ)
      map_one' := by simp
      map_mul' := by simp }).toHomUnits

private theorem continuous_realModularCharacter (H : Type z) [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] :
    Continuous (realModularCharacter H) := by
  have h : Continuous (fun g : H => (modularCharacter g : ℝ)) :=
    NNReal.continuous_coe.comp Langlands.Haar.continuous_modularCharacter_of_locallyCompact
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  have heq : (fun g => ((realModularCharacter H g)⁻¹ : ℝˣ).val) =
      fun g : H => (modularCharacter g⁻¹ : ℝ) := by
    funext g
    rw [← map_inv]
    rfl
  rw [heq]
  exact h.comp continuous_inv

theorem modularCharacter_zeroGroup_eq_one (hR : R.IsInnerType) :
    letI := R.locallyCompactSpace_zeroGroup
    ∀ g : R.zeroGroup, modularCharacter g = 1 := by
  let := R.locallyCompactSpace_zeroGroup
  intro g
  have h := R.abs_character_zeroGroup hR (realModularCharacter R.zeroGroup)
    (continuous_realModularCharacter R.zeroGroup) g
  change |(modularCharacter g : ℝ)| = 1 at h
  apply NNReal.coe_injective
  simpa only [abs_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_one] using h

theorem modularCharacter_eq_one (hR : R.IsInnerType) :
    letI := R.locallyCompactSpace
    ∀ g : G, modularCharacter g = 1 := by
  let := R.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨hc, e, he⟩ := ((splitComponentProduct 𝔸 G R).2.2 hR).1
  intro g
  obtain ⟨⟨g₀, a⟩, rfl⟩ := e.surjective g
  rw [he, map_mul]
  have h₀ := R.mem_zeroGroup_iff_abs.mp g₀.property (realModularCharacter G)
    (continuous_realModularCharacter G)
  change |(modularCharacter (g₀ : G) : ℝ)| = 1 at h₀
  have hg₀ : modularCharacter (g₀ : G) = 1 := by
    apply NNReal.coe_injective
    simpa only [abs_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_one] using h₀
  have hcomm : (fun x : G => x * (a : G)) = fun x => (a : G) * x :=
    funext (Subgroup.mem_center_iff.mp (hc a.property))
  have ha : modularCharacter (a : G) = 1 := by
    have hm : map (fun x : G => x * (a : G)) (haar : Measure G) = haar := by
      rw [hcomm, (measurePreserving_mul_left (haar : Measure G) (a : G)).map_eq]
    have hfactor (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [IsMulLeftInvariant ν]
        (hν : ν = haar) : haarScalarFactor ν haar = 1 := by
      subst ν
      exact haarScalarFactor_self _
    change modularCharacterFun (a : G) = 1
    rw [modularCharacterFun_eq_haarScalarFactor (haar : Measure G)]
    exact hfactor _ hm
  rw [hg₀, ha, one_mul]

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

theorem isMulRightInvariant_zeroGroup_haar (hR : R.IsInnerType) (μ : Measure R.zeroGroup)
    [IsHaarMeasure μ] : μ.IsMulRightInvariant := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  refine ⟨fun g => ?_⟩
  have h := R.modularCharacter_zeroGroup_eq_one hR g
  change modularCharacterFun g = 1 at h
  rw [map_right_mul_eq_modularCharacterFun_smul μ g, h, one_smul]

theorem isInvInvariant_zeroGroup_haar (hR : R.IsInnerType) (μ : Measure R.zeroGroup)
    [IsHaarMeasure μ] : μ.IsInvInvariant := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  refine ⟨?_⟩
  simpa only [R.modularCharacter_zeroGroup_eq_one hR, ENNReal.coe_one, withDensity_const,
    one_smul] using (Langlands.Haar.haarInversionDensity R.zeroGroup μ).1

end Langlands.RealReductive.RealReductiveGroup
