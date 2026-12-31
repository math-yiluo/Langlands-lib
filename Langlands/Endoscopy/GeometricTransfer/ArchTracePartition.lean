import Langlands.Endoscopy.GeometricTransfer.ArchTwistedTrace

/-! # Splitting archimedean distributions over geometric classes -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean ArchIntegrals
open Langlands.AlgebraicGeometry.PointTopology
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} {U : Set (rationalPoints H)}

/-- A finite presentation of a union of geometric semisimple classes. -/
structure TraceClasses (θ : H ≅ H) (U : Set (rationalPoints H)) where
  reductive : IsConnectedReductive H
  outer : FiniteGeometricOuterOrder θ
  reps : Set (rationalPoints H)
  finite : reps.Finite
  semisimple : ∀ p ∈ reps, TwistedSemisimple θ p
  mem : ∀ t, t ∈ U ↔ TwistedSemisimple θ t ∧ ∃ p ∈ reps, geometricConjugate θ p t

namespace TraceClasses
variable (C : TraceClasses θ U)

abbrev coords := TwistedTrace.coordinates C.reductive θ
abbrev Space := Fin C.coords.size → ℂ
abbrev value : rationalPoints H → C.Space := C.coords.complexValue (TwistedTrace.embedding F)

def parameters : Set C.Space := C.value '' C.reps

theorem finite_parameters : C.parameters.Finite := C.finite.image _

def piece (i : C.parameters) : Set (rationalPoints H) :=
  {t | TwistedSemisimple θ t ∧ C.value t = i.val}

theorem eq_iff {x y : rationalPoints H} (hx : TwistedSemisimple θ x) (hy : TwistedSemisimple θ y) :
    C.value x = C.value y ↔ geometricConjugate θ x y :=
  (C.coords.complexValue_eq _).trans (C.coords.eq_iff C.reductive C.outer hx hy)

theorem mem_iff (x : rationalPoints H) (hx : TwistedSemisimple θ x) :
    x ∈ U ↔ C.value x ∈ C.parameters := by
  rw [C.mem, and_iff_right hx]
  exact exists_congr fun p => and_congr_right fun hp => (C.eq_iff (C.semisimple p hp) hx).symm

theorem piece_class (i : C.parameters) : ∃ r ∈ C.reps,
    C.piece i = {t | TwistedSemisimple θ t ∧ geometricConjugate θ r t} := by
  obtain ⟨r, hr, he⟩ := i.property
  refine ⟨r, hr, ?_⟩
  ext t
  exact and_congr_right fun ht => by rw [← he, eq_comm, C.eq_iff (C.semisimple r hr) ht]

theorem piece_fiber (i : C.parameters) : C.value ⁻¹' {i.val} = overSemisimple θ (C.piece i) :=
  (C.coords.complexValue_jordan _ C.reductive).preimage fun _ ht => and_iff_right ht

variable [IsAffine H.X.left]

theorem support : SupportParameter θ U C.value C.parameters :=
  SupportParameter.of_jordan (C.coords.continuous _) (fun h => C.coords.complexValue_geometric _ h)
    (C.coords.complexValue_jordan _ C.reductive) C.mem_iff

variable [IsAffine J.X.left] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]

section Source
variable (D : SourceData θ) (M : Neutral D) (V : Type u)
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints H)]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints H)] (h : SourceConverges D V)

/-- Localization at each realized semisimple class on the invariant quotient. -/
def sourcePartition : (ArchIntegrals.invariant D M V h).GermPartition
    (overSemisimple θ U) (fun i : C.parameters => overSemisimple θ (C.piece i)) := by
  let _ := rationalPoint_locallyCompactSpace F H
  let _ := rationalPoint_t2Space F H
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints H) 𝓘(ℝ, V)
  let A := ArchIntegrals.invariant D M V h
  let B := ArchTest.source 𝓘(ℝ, V) (rationalPoints H)
  let _ : Module ℝ A.tests.Test := inferInstanceAs (Module ℝ B.tests)
  let _ : IsScalarTower ℝ ℂ A.tests.Test := inferInstanceAs (IsScalarTower ℝ ℂ B.tests)
  let _ : LocallyConvexSpace ℝ A.tests.Test := B.locallyConvex
  have hc := ArchTest.source_complete V (rationalPoints H)
  have hf : (invariantStages D M V h).FinalTo A.Q :=
    B.finalTo_quotient (CompactExhaustion.choice _) measureFrame (source D M V h)
      hc (continuous_source D M V h hc) A
  have sm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, C.Space) ∞ C.value :=
    C.coords.smooth _ V (MonoidHom.id _) continuous_id
  have cut := invariant_cutoffs D M V h C.value sm (fun p x => C.support.conj p.val x)
  let _ := C.finite_parameters.fintype
  apply (invariantStages D M V h).fiberPartition hf (fun p : Regular θ => C.value p.val)
    C.parameters
  · rw [← C.support.fiber]
    exact cut _ C.finite_parameters.isClosed
  · intro i
    rw [← C.piece_fiber i, ← nhdsSet_singleton]
    exact cut _ isClosed_singleton

variable [Fintype C.parameters]

def sourceSum : (∀ i, ArchIntegrals.sourceOver D M V h (C.piece i)) ≃ₗ[ℂ] ArchIntegrals.sourceOver D M V h U :=
  (C.sourcePartition D M V h).geomEquiv (fun x => {y | (rationalTwist θ).IsConjugate ⊤ x y})

@[simp] theorem sourceSum_apply (d : ∀ i, ArchIntegrals.sourceOver D M V h (C.piece i)) (x : I D M V h) :
    (C.sourceSum D M V h d).val x = ∑ i, (d i).val x :=
  (C.sourcePartition D M V h).geomEquiv_apply _ d x

end Source

section Target
variable (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
  [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]

/-- The same class parameter for auxiliary and stable distributions. -/
def target (E : Auxiliary θ φ) : TargetFibers E W C.Space C.parameters U where
  value := C.value
  continuous := C.support.continuous
  smooth := C.coords.smooth _ W E.project E.continuous_project
  invariant p x := C.support.conj (E.project p.val) x
  constant _ _ h := C.support.geometric (E.geometric_project h)
  jordan := C.coords.complexValue_jordan _ C.reductive
  mem := C.mem_iff

variable {S : StableData E} (k : StableConverges S W)
  (T : ∀ p : Regular φ, StableRepresentatives φ p) [Fintype C.parameters]

def stableSum : (∀ i, ArchIntegrals.stableOver S W k T (C.piece i)) ≃ₗ[ℂ] ArchIntegrals.stableOver S W k T U :=
  (C.target W E).stableSum k T

def auxiliarySum : (∀ i, auxiliaryOver S W k (C.piece i)) ≃ₗ[ℂ] auxiliaryOver S W k U :=
  (C.target W E).auxiliarySum k

@[simp] theorem stableSum_apply (d : ∀ i, ArchIntegrals.stableOver S W k T (C.piece i)) (x : SI S W k T) :
    (C.stableSum W k T d).val x = ∑ i, (d i).val x :=
  (C.target W E).stableSum_apply k T d x

@[simp] theorem auxiliarySum_apply (d : ∀ i, auxiliaryOver S W k (C.piece i))
    (x : (upstairs S W k).Q) : (C.auxiliarySum W k d).val x = ∑ i, (d i).val x :=
  (C.target W E).auxiliarySum_apply k d x

theorem stable_sum_iff (d : ∀ i, auxiliaryOver S W k (C.piece i)) :
    (∀ f : (aux S W).tests, (∀ p, stable S W k T p f = 0) →
      (C.auxiliarySum W k d).val ((upstairs S W k).proj f) = 0) ↔
    ∀ i, ∀ f : (aux S W).tests, (∀ p, stable S W k T p f = 0) →
      (d i).val ((upstairs S W k).proj f) = 0 :=
  (C.target W E).stable_sum_iff k T d

end Target
end TraceClasses
end Langlands.Endoscopy.GeometricTransfer
