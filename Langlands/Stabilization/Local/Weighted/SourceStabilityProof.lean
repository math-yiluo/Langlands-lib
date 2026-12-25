import Langlands.Stabilization.Local.Weighted.SourceStabilityStatement

/-! # Measured criteria and orbital support -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (A : SourceSpace F)

private theorem eval_support (p : Regular A.α) {S : Set (rationalPoints A.G)}
    (hs : ∀ a, (rationalTwist A.α).conj a p.val ∈ S) :
    A.tests.eval p ∈ onSet (A := A.tests)
      (schwartzBruhatSubmodule (rationalPoints A.G)).subtype id S := by
  intro f hf
  let B := rationalTwist A.α
  let g : SchwartzBruhat (rationalPoints A.G) := f
  have hz : weightedOrbit B p.val (A.D.le p) A.D.ω g = 0 := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a =>
        have ha : (show SchwartzBruhat (rationalPoints A.G) from f) (B.conj a p.val) = 0 :=
          hf _ (hs a)
        rw [descend_mk]
        exact mul_eq_zero_of_right _ ha
    · rfl
  change sqrtDiscriminant A.α p.val * ∫ q, weightedOrbit B p.val (A.D.le p) A.D.ω g q
    ∂(A.D.neutral p).ν = 0
  simp [hz]

private theorem eval_geom (p : Regular A.α) : A.tests.eval p ∈ sourceGeom A := by
  let S := {x | (rationalTwist A.α).IsConjugate ⊤ p.val x}
  refine ⟨S, ⟨{p.val}, Set.finite_singleton _, fun x hx => ⟨p.val, rfl, hx⟩⟩, ?_⟩
  exact eval_support A p (S := S) (fun a => ⟨a, Subgroup.mem_top a, rfl⟩)

private theorem row_eq (R : StableSource A) (p : Regular A.α) :
    stableRow A.tests (sourceRows A R) p = ∑ r ∈ (R.classes p).reps, A.tests.eval r := by
  simp only [stableRow, sourceRows, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  erw [Finsupp.linearCombination_single, one_smul]

private theorem row_stable (R : StableSource A) (p : Regular A.α) :
    stableRow A.tests (sourceRows A R) p ∈ stableSourceGeom A R := by
  constructor
  · rw [row_eq]
    exact Submodule.sum_mem _ fun r _ => eval_geom A r
  · change stableRow A.tests (sourceRows A R) p ∈ (stableKernel A.tests (sourceRows A R)).dualAnnihilator
    erw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [stableKernel, Submodule.mem_iInf] at hx
    exact hx p

variable (M X : SourceSpace F) (D : Submodule ℂ (Dist M.tests))
  (I : Dist M.tests →ₗ[ℂ] Dist X.tests)

private theorem agree (J : Dist M.tests →ₗ[ℂ] Dist X.tests) :
    MeasuredAgreement M X D I J ↔ ∀ T ∈ D, I T = J T := by
  let dcoord := HaarLine.distCoord M.D.dg D
  let tcoord := HaarLine.testCoord X.D.dg X.tests.Q
  constructor
  · intro h T hT
    apply LinearMap.ext
    intro x
    obtain ⟨t, ht⟩ := dcoord.surjective ⟨T, hT⟩
    obtain ⟨f, rfl⟩ := tcoord.surjective x
    have e := h t f
    change I (dcoord t).val (tcoord f) = J (dcoord t).val (tcoord f) at e
    rw [ht] at e
    exact e
  · intro h t f
    exact LinearMap.congr_fun (h (dcoord t).val (dcoord t).property) (tcoord f)

private theorem stable (R : StableSource X) :
    MeasuredStability M X R D I ↔ ∀ T ∈ D, I T ∈ stableDual X.tests (sourceRows X R) := by
  let dcoord := HaarLine.distCoord M.D.dg D
  let tcoord := HaarLine.testCoord X.D.dg X.tests.Q
  constructor
  · intro h T hT
    rw [stableDual, Submodule.mem_dualAnnihilator]
    intro x hx
    obtain ⟨t, ht⟩ := dcoord.surjective ⟨T, hT⟩
    obtain ⟨f, rfl⟩ := tcoord.surjective x
    have e := h t f hx
    change I (dcoord t).val (tcoord f) = 0 at e
    rw [ht] at e
    exact e
  · intro h t f hf
    have e := h (dcoord t).val (dcoord t).property
    rw [stableDual, Submodule.mem_dualAnnihilator] at e
    exact e (tcoord f) hf

theorem sourceStabilityLaws : SourceStabilityLaws.{u} := by
  intro F _ _ _ _ M X
  refine ⟨fun L => ⟨?_, ?_⟩, fun R p => ⟨row_stable X R p, ?_⟩,
    fun D I => ⟨agree M X D I, stable M X D I⟩⟩
  · rintro T ⟨R, hr, ht⟩
    refine ⟨regularOrbits L R, ⟨(fun r : L.L.regular => r.val.val) '' R, hr.image _, ?_⟩, ht⟩
    rintro x ⟨r, hx, he⟩
    exact ⟨r.val.val, ⟨r, hx, rfl⟩, he⟩
  · intro p
    refine ⟨{p}, Set.finite_singleton _, ?_⟩
    exact eval_support M p.val (S := regularOrbits L {p})
      (fun a => ⟨p, rfl, a, Subgroup.mem_top a, rfl⟩)
  · intro f
    erw [row_eq, LinearMap.sum_apply]
    rfl

end Langlands.Stabilization.Local.Weighted
