import Langlands.Covering.CentralCoverSmoothEisensteinStatements
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSmoothSections
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering

/-! # The standard Borel inducing subgroup and its character -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory
open Langlands.Covering.CentralCover
open Langlands.Global Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.GeneralLinear
open NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {C : Type w} [CommGroup C]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) C)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

local notation "E" => D.cocycle.Extension
local notation "T" => kpAdelicTorusPreimage D
local notation "S" => kpRationalPowerCenterSubgroup D c σ
local notation "Z" => kpPowerCenterPreimage D c
local notation "pB" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "lB" => StandardParabolicFamily.l (family K r) (kpBorelIndex K r)

/-- In the standard Borel, maximality and rational containment determine the inducing
subgroup from power-center centrality and maximality of the rational power-center subgroup.
The inducing character is the rational extension of its restriction to the power center. -/
def KPCoverBorelInducingSubgroupStatement : Prop :=
  letI := D.adelicTopology
  (T ⊓ Subgroup.centralizer (S : Set E) = S) →
  (∀ a ∈ Z, ∀ b ∈ T, a * b = b * a) →
  ∀ (H : Subgroup E) (χ : H →* ℂˣ),
    IsCoverTorusInducingCharacter (kpCoverProjection D) pB lB (kpCoverRationalLift D σ) H χ →
    ∃ hHS : H = S, ∃ (ε : C →* ℂˣ) (ω : Z →* ℂˣ),
      Function.Injective ε ∧ IsKPEisensteinCharacter D c σ ε ω ∧
      IsKPRationalExtension D c σ ω (χ.comp (Subgroup.inclusion hHS.ge))

theorem kpCoverBorelInducingSubgroup : KPCoverBorelInducingSubgroupStatement D c σ := by
  intro hSmax hcentral H χ hχ
  let := D.adelicTopology
  obtain ⟨_, hHmax, _, hrat, hcont, htriv, hfaithful⟩ := hχ
  rw [kpBorelLeviPreimage_eq_kpAdelicTorusPreimage D] at hHmax
  rw [kpBorelRationalLeviLift_eq_diagonal_range D σ] at hrat htriv
  have hHT : H ≤ T := hHmax.ge.trans inf_le_left
  have hZH : Z ≤ H := by
    intro x hx
    rw [← hHmax]
    exact ⟨kpPowerCenterPreimage_le_kpAdelicTorusPreimage D c hx,
      Subgroup.mem_centralizer_iff.mpr fun y hy => (hcentral x hx y (hHT hy)).symm⟩
  have hSH : S ≤ H := sup_le hrat hZH
  have hHS : H = S := by
    refine le_antisymm ?_ hSH
    rw [← hSmax]
    exact le_inf hHT ((hHmax.ge.trans inf_le_right).trans (Subgroup.centralizer_le hSH))
  let ω := χ.comp (Subgroup.inclusion hZH)
  let coeff := (inl D.cocycle).codRestrict Z (inl_mem_kpPowerCenterPreimage D c)
  let ε := ω.comp coeff
  refine ⟨hHS, ε, ω, ?_, ?_, ?_⟩
  · intro a b hab
    have hker (x : C) : ((Subgroup.inclusion hZH) (coeff x) : E) ∈ (kpCoverProjection D).ker :=
      (kpCoverKernelCoefficient D x).property
    have heq := hfaithful (hker a) (hker b) hab
    exact kpCoverKernelCoefficient_injective D
      (Subtype.ext (congrArg (fun x : H => (x : E)) heq))
  · refine ⟨hcont.comp (continuous_subtype_val.subtype_mk _), fun _ => rfl, ?_⟩
    intro t x hx
    exact htriv (Subgroup.inclusion hZH x) ⟨t, hx.symm⟩
  · refine ⟨fun _ => rfl, ?_⟩
    intro t x hx
    exact htriv (Subgroup.inclusion hHS.ge x) ⟨t, hx.symm⟩

end Langlands.KazhdanPatterson
