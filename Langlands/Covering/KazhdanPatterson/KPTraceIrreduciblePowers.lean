import Langlands.Covering.KazhdanPatterson.KPTracePowerOperators
import Langlands.Covering.KazhdanPatterson.KPTraceSummandCompression
import Langlands.Covering.KazhdanPatterson.KPSimpleRootFixedLevelChartFormula
import Langlands.Covering.KazhdanPatterson.KPDiscreteArchimedeanFactorProof
import Batteries.Tactic.OpenPrivate

/-! # Power traces on an irreducible archimedean subspace -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global
open Langlands.Analysis Langlands.Analysis.OperatorIdeals KPArchRadial
open Langlands.TraceFormula.IsotypicTrace Langlands.UnitaryOccurrence
open scoped Classical
attribute [local instance] trivialCoefficientAction

section Action
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- The local analytic condition on a smoothing test. It acts by a trace-class
operator on every continuous irreducible isometric action. -/
def KPTraceSmoothing (μ : Measure G) (f : G → ℂ) : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)), (∀ g x, ‖π g x‖ = ‖x‖) →
    (∀ x, Continuous fun g => π g x) → Archimedean.IsTopologicallyIrreducible π →
    ∃ Y : H →L[ℂ] H, IsTraceClass Y ∧ ∀ x, Y x = ∫ g, f g • π g x ∂μ

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] [IsInvInvariant μ] {F : ℕ → G → ℂ} {a : ℝ}

theorem KPTraceSmoothing.values (hs : KPTraceSmoothing μ (F 1))
    (h : IsScaledPowerFamily μ F a)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (R : G →* (X →L[ℂ] X)) (hn : ∀ g x, ‖R g x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun g => R g x)
    (W : Submodule ℂ X) [CompleteSpace W] (hi : IsIrreducibleInvariantSubspace R W) :
    ∃ (u : ℕ → ℂ) (m : ℂ → ℕ), KPTracePowerValues h.powerBound u m ∧
      ∀ k : ℕ, ∃ Y : W →L[ℂ] W, IsTraceClass Y ∧
        (∀ w : W, (Y w : X) = ∫ g, F (2*k+1) g • R g w ∂μ) ∧
        operatorTrace Y = (a : ℂ) * u k := by
  let π := restrictAction R W hi.2.2.1
  have hn' : ∀ g w, ‖π g w‖ = ‖w‖ := fun g w => hn g w
  have hc' : ∀ w, Continuous fun g => π g w := fun w => (hc w).subtype_mk _
  have hm : ∀ w, AEStronglyMeasurable (fun g => π g w) μ := fun w => (hc' w).aestronglyMeasurable
  obtain ⟨Y,ht,he⟩ := hs π hn' hc' ⟨Submodule.nontrivial_iff_ne_bot.mpr hi.1,
    restrictAction_irreducible R W hi.2.2.1 hi.2.2.2⟩
  have eq : Y = h.integrated π hn' hm 1 := ContinuousLinearMap.ext he
  rw [eq] at ht
  obtain ⟨u,m,hu,_,htr⟩ := h.exists_powerValues π hn' hm ht
  refine ⟨u,m,hu,fun k => ⟨_,(htr k).1,?_,(htr k).2⟩⟩
  intro w
  have hint := isometricActionIntegrand_integrable μ π hn' hm _ (h.integrable (2*k+1)) w
  exact (W.subtypeL.integral_comp_comm hint).symm
end Action

section Block
open private voidPlaces from Langlands.Covering.KazhdanPatterson.KPFixedCentreSecondBlock
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "S" => kpArchimedeanPlaces K
local notation "P" => ∀ i : ↥(kpArchimedeanPlaces K), (D.localCocycle i.val).Extension
variable [Fintype ↥(kpArchimedeanPlaces K)]

theorem kpSecondBlock_surjects (d : kpPureArchimedeanSubgroup D) :
    ∃ y : P, D.kpSecondBlock S y = d.val := by
  obtain ⟨x,hx,hd⟩ := exists_kpArchimedeanCoverRepresentative D d
  refine ⟨fun i => x i.val, ?_⟩
  rw [D.kpSecondBlock_eq, ← hd]
  apply congrArg D.coverMap
  refine Eq.trans ?_ hx
  apply RestrictedProduct.ext
  intro i
  by_cases hi : i ∈ S
  · rw [D.restrictIn_apply_of_mem _ hi, D.restrictIn_apply_of_mem _ hi]
    exact kpBlockMap.second _ (fun p : Empty => p.elim) _ ⟨i,hi⟩
  rw [D.restrictIn_apply_of_notMem _ hi, D.restrictIn_apply_of_notMem _ hi]

/-- Irreducibility on the pure archimedean subgroup gives irreducibility
for the action of the product of the local covers. -/
theorem kpSecondBlock_irreducible (hr : r ≠ 0)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (R : D.cocycle.Extension →* (X →L[ℂ] X)) (W : Submodule ℂ X)
    (hi : IsIrreducibleInvariantSubspace (R.comp (kpPureArchimedeanSubgroup D).subtype) W) :
    IsIrreducibleInvariantSubspace (R.comp (D.kpSecondBlock S)) W := by
  refine ⟨hi.1,hi.2.1,fun y => ?_,fun Q hQ hc h => hi.2.2.2 Q hQ hc ?_⟩
  · have hm : D.kpSecondBlock S y ∈ kpPureArchimedeanSubgroup D := by
      rw [D.kpSecondBlock_eq]
      exact kpArchPartMem D hr _
    exact hi.2.2.1 ⟨_,hm⟩
  intro d
  obtain ⟨y,hy⟩ := kpSecondBlock_surjects D d
  change ∀ x ∈ Q, R d.val x ∈ Q
  rw [← hy]
  exact h y
end Block
end Langlands.KazhdanPatterson
