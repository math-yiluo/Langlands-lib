import Langlands.Endoscopy.GeometricTransfer.ArchGeometricPartition
import Langlands.Endoscopy.GeometricTransfer.ArchContinuousTransfer

/-! # Stable and auxiliary distributions over finite parameter sets -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u b
variable {F : Type u} [RCLike F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  {Q : Type b} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- A parameter for prescribing the support in the base of the auxiliary extension. -/
structure TargetFibers (E : Auxiliary θ φ) (W : Type u) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)] (Q : Type b)
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (s : Set Q) (U : Set (rationalPoints H)) where
  value : rationalPoints H → Q
  continuous : Continuous value
  smooth : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, Q) ∞ (value ∘ E.project)
  invariant : ∀ (p : Regular φ) x,
    value ((rationalTwist θ).conj x (E.project p.val)) = value (E.project p.val)
  constant : ∀ p q : Regular φ, geometricConjugate φ p.val q.val →
    value (E.project q.val) = value (E.project p.val)
  jordan : JordanParameter θ value
  mem : ∀ t, TwistedSemisimple θ t → (t ∈ U ↔ value t ∈ s)

namespace TargetFibers
variable {s : Set Q} {U : Set (rationalPoints H)} (B : TargetFibers E W Q s U)
  {S : StableData E} (k : StableConverges S W) (T : ∀ p : Regular φ, StableRepresentatives φ p)

def piece (i : s) : Set (rationalPoints H) := {t | TwistedSemisimple θ t ∧ B.value t = i.val}

omit [FiniteDimensional ℝ Q] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] in
theorem piece_subset (i : s) : B.piece i ⊆ U := fun t ht =>
  (B.mem t ht.1).mpr (ht.2.symm ▸ i.prop)

private theorem individual_cutoffs (V : Set Q) (hV : IsClosed V) :
    (upstairs S W k).Cutoffs ((B.value ∘ E.project) ⁻¹' V)
      (near (fun p : Regular φ => B.value (E.project p.val)) V) := by
  refine ArchTest.Space.cutoffs (aux S W) measureFrame (individual S W k) B.value
    (fun p : Regular φ => B.value (E.project p.val)) V hV B.continuous B.smooth
    (aux_compactImage S W) (aux_multipliers S W) ?_
  intro p f hf
  refine individual_zero S W k p f fun x => hf _ ?_
  rw [E.project_conj, B.invariant p]

variable [Fintype s]

private def partition (A : ArchOrbital.{u,u,u}) (R : A.TestStages.{u,u,u,u})
    (hf : R.FinalTo A.Q) (r : A.tests.Index → Q) (p : A.X → rationalPoints H)
    (hc : ∀ V : Set Q, IsClosed V → A.Cutoffs ((B.value ∘ p) ⁻¹' V) (near r V)) :
    A.GermPartition (p ⁻¹' overSemisimple θ U) (fun i : s => p ⁻¹' overSemisimple θ (B.piece i)) := by
  apply R.fiberPartition hf r s
  · rw [← B.jordan.preimage B.mem]
    exact hc s (Set.toFinite s).isClosed
  · intro i
    have h : ∀ t, TwistedSemisimple θ t → (t ∈ B.piece i ↔ B.value t ∈ ({i.val} : Set Q)) :=
      fun _ ht => ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
    rw [← B.jordan.preimage h, ← nhdsSet_singleton]
    exact hc _ isClosed_singleton

/-- Partition of the stable test quotient over the semisimple support. -/
def stablePartition : (stableSpace S W k T).GermPartition (E.project ⁻¹' overSemisimple θ U)
    (fun i : s => E.project ⁻¹' overSemisimple θ (B.piece i)) := by
  let _ := rationalPoint_locallyCompactSpace F J
  let _ := rationalPoint_locallyCompactSpace F H
  let _ := rationalPoint_t2Space F H
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints J) 𝓘(ℝ, W)
  let A := stableSpace S W k T
  let _ : Module ℝ A.tests.Test := inferInstanceAs (Module ℝ (aux S W).tests)
  let _ : IsScalarTower ℝ ℂ A.tests.Test := inferInstanceAs (IsScalarTower ℝ ℂ (aux S W).tests)
  let _ : LocallyConvexSpace ℝ A.tests.Test := (aux S W).locallyConvex
  have h := ArchTest.auxiliary_complete W E.includeCenter S.χ E.continuous_project
  exact B.partition A (stableStages S W k T)
    ((aux S W).finalTo_quotient (CompactExhaustion.choice _) measureFrame (stable S W k T)
      h (continuous_stable S W k h T) A) (fun p : Regular φ => B.value (E.project p.val))
    E.project (stable_cutoffs S W k T B.value B.continuous B.smooth B.invariant B.constant)

/-- Partition for the same supports before stable summation. -/
def individualPartition : (upstairs S W k).GermPartition (E.project ⁻¹' overSemisimple θ U)
    (fun i : s => E.project ⁻¹' overSemisimple θ (B.piece i)) := by
  let _ := rationalPoint_locallyCompactSpace F J
  let _ := rationalPoint_locallyCompactSpace F H
  let _ := rationalPoint_t2Space F H
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints J) 𝓘(ℝ, W)
  let A := upstairs S W k
  let _ : Module ℝ A.tests.Test := inferInstanceAs (Module ℝ (aux S W).tests)
  let _ : IsScalarTower ℝ ℂ A.tests.Test := inferInstanceAs (IsScalarTower ℝ ℂ (aux S W).tests)
  let _ : LocallyConvexSpace ℝ A.tests.Test := (aux S W).locallyConvex
  have h := ArchTest.auxiliary_complete W E.includeCenter S.χ E.continuous_project
  exact B.partition A (individualStages S W k)
    ((aux S W).finalTo_quotient (CompactExhaustion.choice _) measureFrame (individual S W k)
      h (continuous_individual S W k h) A) (fun p : Regular φ => B.value (E.project p.val))
    E.project (B.individual_cutoffs k)

/-- The finite sum of stable distributions on the individual fibers. -/
def stableSum : (∀ i : s, stableOver S W k T (B.piece i)) ≃ₗ[ℂ] stableOver S W k T U :=
  (B.stablePartition k T).sumEquiv

/-- The finite sum on geometric auxiliary distributions. -/
def auxiliarySum : (∀ i : s, auxiliaryOver S W k (B.piece i)) ≃ₗ[ℂ] auxiliaryOver S W k U :=
  (B.individualPartition k).geomEquiv (fun x => {y | (rationalTwist θ).IsConjugate ⊤ x (E.project y)})

@[simp] theorem stableSum_apply (d : ∀ i : s, stableOver S W k T (B.piece i)) (x : SI S W k T) :
    (B.stableSum k T d).val x = ∑ i, (d i).val x :=
  (B.stablePartition k T).sumEquiv_apply d x

@[simp] theorem auxiliarySum_apply (d : ∀ i : s, auxiliaryOver S W k (B.piece i))
    (x : (upstairs S W k).Q) : (B.auxiliarySum k d).val x = ∑ i, (d i).val x :=
  (B.individualPartition k).geomEquiv_apply _ d x

/-- Factoring the sum through stable orbital integrals is equivalent to factoring
with the corresponding distribution at each individual parameter. -/
theorem sum_comp_iff (e : ∀ i : s, stableOver S W k T (B.piece i))
    (d : ∀ i : s, auxiliaryOver S W k (B.piece i)) :
    (B.stableSum k T e).val.comp (stabilize S W k T) = (B.auxiliarySum k d).val ↔
      ∀ i, (e i).val.comp (stabilize S W k T) = (d i).val := by
  constructor
  · intro h
    let P := B.individualPartition k
    let a : ∀ i : s, (upstairs S W k).supported (E.project ⁻¹' overSemisimple θ (B.piece i)) :=
      fun i => ⟨(e i).val.comp (stabilize S W k T), fun f hf => (e i).prop f hf⟩
    let b : ∀ i : s, (upstairs S W k).supported (E.project ⁻¹' overSemisimple θ (B.piece i)) :=
      fun i => ⟨(d i).val, (d i).prop.2⟩
    have he : a = b := by
      apply P.sumEquiv.injective
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro x
      have hx := DFunLike.congr_fun h x
      rw [ContinuousLinearMap.comp_apply, stableSum_apply, auxiliarySum_apply] at hx
      rw [P.sumEquiv_apply, P.sumEquiv_apply]
      exact hx
    exact fun i => congrArg Subtype.val (congrFun he i)
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply, stableSum_apply, auxiliarySum_apply]
    exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (h i) x

/-- An auxiliary sum is stable exactly when its summands are stable. -/
theorem stable_sum_iff (d : ∀ i : s, auxiliaryOver S W k (B.piece i)) :
    (∀ f : (aux S W).tests, (∀ p, stable S W k T p f = 0) →
      (B.auxiliarySum k d).val ((upstairs S W k).proj f) = 0) ↔
    ∀ i, ∀ f : (aux S W).tests, (∀ p, stable S W k T p f = 0) →
      (d i).val ((upstairs S W k).proj f) = 0 := by
  constructor
  · intro h i
    obtain ⟨e, he, _⟩ := (stableOver_iff S W k T U _).mp h
    obtain ⟨a, rfl⟩ := (B.stableSum k T).surjective e
    have hi := (B.sum_comp_iff k T a d).mp he i
    intro f hf
    rw [← hi, ContinuousLinearMap.comp_apply]
    have hz : (stableSpace S W k T).proj f = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.mem_iInf _).mpr hf)
    change (a i).val ((stableSpace S W k T).proj f) = 0
    rw [hz, map_zero]
  · intro h f hf
    rw [auxiliarySum_apply]
    exact Finset.sum_eq_zero fun i _ => h i f hf

theorem forgetStable_sum (R : OrbitRepresentatives θ U)
    (r : ∀ i : s, OrbitRepresentatives θ (B.piece i))
    (e : ∀ i : s, stableOver S W k T (B.piece i)) :
    forgetStable S W k T R (B.stableSum k T e) =
      B.auxiliarySum k (fun i => forgetStable S W k T (r i) (e i)) := by
  apply Subtype.ext
  exact (B.sum_comp_iff k T e _).mpr (fun _ => rfl)

end TargetFibers
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
