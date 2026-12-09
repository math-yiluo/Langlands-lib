import Langlands.AllField.Representation.Parabolic.FlattenedJacquetQuotientProof
import Langlands.BaseChange.CuspFormConvolution
import Langlands.BaseChange.KappaCompactConstantTermCovariance
import Langlands.BaseChange.RefinementRadicalHaar

/-! # Determinant-weighted normalized constant terms in stages -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory ParabolicConstantTerm TwistedVanDijk
open scoped BigOperators

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  (κ : Fˣ →* Circle) (hκ : Continuous κ)

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
  [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]

local notation "T" => LocalFieldData.ofInstances F
set_option quotPrecheck false in
local notation "V" => (∀ i, (S i).unipotentSubgroup F)
set_option quotPrecheck false in
local notation "K" => (∀ i : Fin B.length, standardMaximalCompact F (B.size i))
local notation "μV" => Measure.pi (fun i : Fin B.length => orbitalDescentRadicalHaar (E := F) (S i))
local notation "μK" => Measure.pi (fun i : Fin B.length => standardCompactHaar F (B.size i))

/-- The value of the weighted product-Levi constant term at the inner Levi coordinates. -/
def kappaRefinedConstantTerm (g : SchwartzBruhat (B.Levi F)) (m : ∀ i, (S i).Levi F) : ℂ :=
  ((T).refinedLeviHalfModulus B S (refinedLeviEquiv F B S m) : ℂ) *
    ∫ v : V, ∫ k : K,
      let a : B.Levi F := fun i => (k i).val
      let x : B.Levi F := fun i => (S i).leviEmbedding F (m i) * (v i).val
      ((κ (determinant (B.leviEmbedding F a)) : Circle) : ℂ) * g (a⁻¹ * x * a)
    ∂μK ∂μV

/-- The determinant-weighted normalized constant term for a flattened parabolic equals
the iterated constant term evaluated in the inner Levi coordinates. -/
def KappaConstantTermStagesStatement : Prop :=
  ∀ (f : SchwartzBruhat (GeneralLinear n F)) (m : (B.flatten S).Levi F),
    kappaParabolicConstantTerm F (B.flatten S) κ hκ f m =
      kappaRefinedConstantTerm F B S κ (kappaParabolicConstantTerm F B κ hκ f)
        (flattenedLeviProductEquiv F B S m)

set_option maxHeartbeats 1600000 in
theorem kappaConstantTermStages : KappaConstantTermStagesStatement F B S κ hκ := by
  intro f m
  let C := B.flatten S
  let m₁ := flattenedLeviEquiv F B S m
  let m₀ : B.Levi F := m₁.val
  let e := refinementRadicalProductHomeomorph (F := F) B S
  let μU := orbitalDescentRadicalHaar (E := F) B
  let μC := orbitalDescentRadicalHaar (E := F) C
  let g := kappaParabolicConstantTerm F B κ hκ f
  let fK := kappaCompactAverage F κ hκ (standardCompactHaar F n) f
  let ψ : C.unipotentSubgroup F → ℂ := fun u => fK (C.leviEmbedding F m * u.val)
  let v₀ (v : V) : B.Levi F := fun i => (v i).val
  have hψ : Integrable ψ μC := by
    change Integrable (fun u : C.unipotentSubgroup F =>
      fK (C.leviEmbedding F m * u.val)) μC
    simpa only [mul_one] using integrable_comp_mul_coe_mul
      (C.isClosed_unipotentSubgroup F) μC fK (C.leviEmbedding F m) 1
  have hpres : MeasurePreserving e (Measure.prod μV μU) μC := refinementRadicalHaar B S
  have hFubini : (∫ u, ψ u ∂μC) = ∫ v, ∫ u, ψ (e (v, u)) ∂μU ∂μV := by
    calc
      _ = ∫ x, ψ (e x) ∂Measure.prod μV μU :=
        (hpres.integral_comp e.toMeasurableEquiv.measurableEmbedding ψ).symm
      _ = _ := integral_prod (ψ ∘ e) (hpres.integrable_comp_of_integrable hψ)
  have hmodulus : ((T).leviHalfModulus C m : ℂ) =
      ((T).refinedLeviHalfModulus B S m₁ : ℂ) * ((T).leviHalfModulus B m₀ : ℂ) := by
    rw [(T).flattenedLeviHalfModulus B S, Units.val_mul]
    exact mul_comm _ _
  have houter (v : V) : g (m₀ * v₀ v) =
      ((T).leviHalfModulus B m₀ : ℂ) * ∫ u, ψ (e (v, u)) ∂μU := by
    let vR : refinedUnipotent F B S :=
      (QuotientIntegration.piSubgroupHomeomorph (fun i => (S i).unipotentSubgroup F)).symm v
    have hv : (T).leviHalfModulus B (v₀ v) = 1 :=
      (T).leviHalfModulus_refinedUnipotent B S vR
    change kappaParabolicConstantTerm F B κ hκ f (m₀ * v₀ v) = _
    rw [kappaParabolicConstantTerm_apply_average, map_mul, hv, mul_one]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with u
    change fK (B.leviEmbedding F (m₀ * v₀ v) * u.val) =
      fK (C.leviEmbedding F m * (refinementRadicalProductHomeomorph B S (v, u)).val)
    have hm : B.leviEmbedding F m₀ = C.leviEmbedding F m :=
      flattenedLeviEquiv_embedding F B S m
    rw [refinementRadicalProductHomeomorph_val, map_mul, hm, mul_assoc]
  have hinner : kappaRefinedConstantTerm F B S κ g (flattenedLeviProductEquiv F B S m) =
      ((T).refinedLeviHalfModulus B S m₁ : ℂ) * ∫ v, g (m₀ * v₀ v) ∂μV := by
    unfold kappaRefinedConstantTerm
    congr 1
    apply integral_congr_ae
    filter_upwards [] with v
    have hk (k : K) :
        let a : B.Levi F := fun i => (k i).val
        ((κ (determinant (B.leviEmbedding F a)) : Circle) : ℂ) *
          g (a⁻¹ * (m₀ * v₀ v) * a) = g (m₀ * v₀ v) := by
      let a : B.Levi F := fun i => (k i).val
      have ha : B.leviEmbedding F a ∈ integralGL F n :=
        (leviEmbedding_mem_integralGL_iff B a).mpr (fun i => (k i).property)
      exact kappaCompactConstantTermCovariance F κ hκ B f (m₀ * v₀ v) a ha
    simp only [show ∀ i, (S i).leviEmbedding F (flattenedLeviProductEquiv F B S m i) *
        (v i).val = (m₀ * v₀ v) i from fun _ => rfl]
    simp_rw [hk, integral_const, probReal_univ, one_smul]
  rw [hinner, kappaParabolicConstantTerm_apply_average F κ hκ C]
  change ((T).leviHalfModulus C m : ℂ) * (∫ u, ψ u ∂μC) =
    ((T).refinedLeviHalfModulus B S m₁ : ℂ) * ∫ v, g (m₀ * v₀ v) ∂μV
  simp_rw [houter]
  rw [integral_const_mul, hmodulus, hFubini, mul_assoc]

end Langlands.BaseChange
