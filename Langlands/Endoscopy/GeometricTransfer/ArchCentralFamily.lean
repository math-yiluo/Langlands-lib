import Langlands.Endoscopy.GeometricTransfer.ArchCharacteristic

/-! # Orbital localization at a finite family of twisted central origins -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean ArchIntegrals
open Langlands.AlgebraicGeometry.PointTopology
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

/-- Relabel a partition by an equivalent family of supports. -/
def ArchOrbital.GermPartition.reindex {A : ArchOrbital} {I J : Type*} {S : Set A.X}
    {U : I → Set A.X} {V : J → Set A.X} (P : A.GermPartition S U) (e : J ≃ I)
    (h : ∀ j, U (e j) = V j) : A.GermPartition S V where
  L j := P.L (e j)
  joint := by rw [e.iSup_comp]; exact P.joint
  piece j := by rw [← h j]; exact P.piece _
  select j := P.select (e j)
  keep j := P.keep (e j)
  kill j k hk := P.kill (e j) (e k) (fun he => hk (e.injective he))

namespace CentralFamily
universe u v
variable {F : Type u} [RCLike F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} {Idx : Type v} {n : ℕ}
  (C : Idx → CentralChart θ) (ρ : MatrixRepresentation H (Fin n))

/-- Distinct origins, allowing repetitions in the given list. -/
abbrev origins : Set (rationalPoints H) := range fun i => (C i).base

/-- All shifted characteristic polynomials at once. -/
def value (x : rationalPoints H) (i : Idx) : Fin n → F := (C i).coordinates ρ x

abbrev parameters := value C ρ '' origins C

theorem semisimple {t : rationalPoints H} (ht : t ∈ origins C) : TwistedSemisimple θ t := by
  obtain ⟨i, rfl⟩ := ht
  exact (C i).semisimple

theorem finite [Finite Idx] : (parameters C ρ).Finite := (finite_range _).image _

section Fibers
variable [IsAffineHom H.X.hom] (hρ : IsClosedSubgroup ρ) (hH : IsConnectedReductive H)

include hH in
theorem jordan : JordanParameter θ (value C ρ) := by
  apply (jordanParameter_iff hH θ _).mpr
  intro x
  funext i
  exact (jordanParameter_iff hH θ _).mp ((C i).coordinates_jordan ρ hH) x

include hρ hH in
theorem eq_origin {x t : rationalPoints H} (hx : TwistedSemisimple θ x) (ht : t ∈ origins C)
    (he : value C ρ x = value C ρ t) : x = t := by
  obtain ⟨i, rfl⟩ := ht
  have h : x ∈ (C i).coordinates ρ ⁻¹' {0} :=
    (congrFun he i).trans ((C i).coordinates_base ρ)
  rwa [(C i).coordinates_fiber ρ hρ, overSemisimple_eq_preimage hH,
    mem_preimage, (jordanBase_fixed_iff hH θ).mpr hx, mem_singleton_iff] at h

include hρ hH in
theorem mem (x : rationalPoints H) (hx : TwistedSemisimple θ x) :
    x ∈ origins C ↔ value C ρ x ∈ parameters C ρ := by
  refine ⟨fun h => mem_image_of_mem _ h, ?_⟩
  rintro ⟨t, ht, he⟩
  exact (eq_origin C ρ hρ hH hx ht he.symm).symm ▸ ht

/-- The coordinate values index exactly the distinct origins. -/
def index : origins C ≃ parameters C ρ :=
  Equiv.Set.imageOfInjOn _ _ fun _ hx _ ht he =>
    eq_origin C ρ hρ hH (semisimple C hx) ht he

include hρ hH in
theorem fiber (t : origins C) : value C ρ ⁻¹' {value C ρ t.val} = overSemisimple θ {t.val} := by
  apply (jordan C ρ hH).preimage
  exact fun _ hx => ⟨fun e => congrArg (value C ρ) e, eq_origin C ρ hρ hH hx t.prop⟩

variable [IsAffine H.X.left]

include hρ hH in
theorem support : SupportParameter θ (origins C) (value C ρ) (parameters C ρ) :=
  SupportParameter.of_jordan (continuous_pi fun i => (C i).coordinates_continuous ρ)
    (fun h => funext fun i => (C i).coordinates_geometric ρ h)
    (jordan C ρ hH) (mem C ρ hρ hH)

end Fibers

variable [IsAffine H.X.left] [IsAffine J.X.left] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] [Fintype Idx]
  (hρ : IsClosedSubgroup ρ)

section Source
variable (D : SourceData θ) (M : Neutral D) (V : Type u)
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints H)]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints H)] (h : SourceConverges D V)

/-- Localization on the ordinary twisted orbital quotient. -/
def sourcePartition : (ArchIntegrals.invariant D M V h).GermPartition
    (overSemisimple θ (origins C)) (fun t : origins C => overSemisimple θ {t.val}) := by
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
  have hs := support C ρ hρ D.reductive
  have sm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Idx → Fin n → F) ∞ (value C ρ) :=
    contMDiff_pi_module_iff.mpr fun i =>
      (C i).coordinates_smooth_map ρ V (MonoidHom.id _) continuous_id
  have cut := invariant_cutoffs D M V h (value C ρ) sm (fun p x => hs.conj p.val x)
  let e := index C ρ hρ D.reductive
  letI := (finite C ρ).fintype
  refine ArchOrbital.GermPartition.reindex
    (U := fun i : parameters C ρ => overSemisimple θ {(e.symm i).val}) ?_ e
    (fun t => by rw [e.symm_apply_apply])
  apply (invariantStages D M V h).fiberPartition hf (fun p : Regular θ => value C ρ p.val)
    (parameters C ρ)
  · rw [← hs.fiber]
    exact cut _ (finite C ρ).isClosed
  · intro i
    have he : value C ρ (e.symm i).val = i.val := congrArg Subtype.val (e.apply_symm_apply i)
    rw [← fiber C ρ hρ D.reductive, he, ← nhdsSet_singleton]
    exact cut _ isClosed_singleton

variable [Fintype (origins C)]

def sourceSum : (∀ t : origins C, ArchIntegrals.sourceOver D M V h {t.val}) ≃ₗ[ℂ]
    ArchIntegrals.sourceOver D M V h (origins C) :=
  (sourcePartition C ρ hρ D M V h).geomEquiv (fun x => {y | (rationalTwist θ).IsConjugate ⊤ x y})

@[simp] theorem sourceSum_apply (d : ∀ t : origins C, ArchIntegrals.sourceOver D M V h {t.val}) (x : I D M V h) :
    (sourceSum C ρ hρ D M V h d).val x = ∑ t, (d t).val x :=
  (sourcePartition C ρ hρ D M V h).geomEquiv_apply _ d x

end Source

section Target
variable (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
  [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]

/-- The product parameter on the auxiliary base. -/
def target (E : Auxiliary θ φ) :
    TargetFibers E W (Idx → Fin n → F) (parameters C ρ) (origins C) where
  value := value C ρ
  continuous := (support C ρ hρ E.downstairs.isConnectedReductive).continuous
  smooth := contMDiff_pi_module_iff.mpr fun i =>
    (C i).coordinates_smooth_map ρ W E.project E.continuous_project
  invariant p x := (support C ρ hρ E.downstairs.isConnectedReductive).conj (E.project p.val) x
  constant _ _ h := (support C ρ hρ E.downstairs.isConnectedReductive).geometric (E.geometric_project h)
  jordan := jordan C ρ E.downstairs.isConnectedReductive
  mem := mem C ρ hρ E.downstairs.isConnectedReductive

omit [LocallyOfFiniteType H.X.hom] in
theorem piece (E : Auxiliary θ φ) (t : origins C) :
    (target C ρ hρ W E).piece (index C ρ hρ E.downstairs.isConnectedReductive t) = {t.val} := by
  ext x
  exact ⟨fun h => eq_origin C ρ hρ E.downstairs.isConnectedReductive h.1 t.prop h.2,
    fun h => by rw [mem_singleton_iff] at h; subst x; exact ⟨semisimple C t.prop, rfl⟩⟩

variable {S : StableData E} (k : StableConverges S W)
  (T : ∀ p : Regular φ, StableRepresentatives φ p)

def stablePartition : (stableSpace S W k T).GermPartition
    (E.project ⁻¹' overSemisimple θ (origins C))
    (fun t : origins C => E.project ⁻¹' overSemisimple θ {t.val}) := by
  letI := (finite C ρ).fintype
  exact ((target C ρ hρ W E).stablePartition k T).reindex
    (index C ρ hρ E.downstairs.isConnectedReductive) fun t => by rw [piece]

def auxiliaryPartition : (upstairs S W k).GermPartition
    (E.project ⁻¹' overSemisimple θ (origins C))
    (fun t : origins C => E.project ⁻¹' overSemisimple θ {t.val}) := by
  letI := (finite C ρ).fintype
  exact ((target C ρ hρ W E).individualPartition k).reindex
    (index C ρ hρ E.downstairs.isConnectedReductive) fun t => by rw [piece]

variable [Fintype (origins C)]

def stableSum : (∀ t : origins C, ArchIntegrals.stableOver S W k T {t.val}) ≃ₗ[ℂ]
    ArchIntegrals.stableOver S W k T (origins C) :=
  (stablePartition C ρ hρ W k T).sumEquiv

def auxiliarySum : (∀ t : origins C, auxiliaryOver S W k {t.val}) ≃ₗ[ℂ]
    auxiliaryOver S W k (origins C) :=
  (auxiliaryPartition C ρ hρ W k).geomEquiv
    (fun x => {y | (rationalTwist θ).IsConjugate ⊤ x (E.project y)})

@[simp] theorem stableSum_apply (d : ∀ t : origins C, ArchIntegrals.stableOver S W k T {t.val}) (x : SI S W k T) :
    (stableSum C ρ hρ W k T d).val x = ∑ t, (d t).val x :=
  (stablePartition C ρ hρ W k T).sumEquiv_apply d x

@[simp] theorem auxiliarySum_apply (d : ∀ t : origins C, auxiliaryOver S W k {t.val})
    (x : (upstairs S W k).Q) :
    (auxiliarySum C ρ hρ W k d).val x = ∑ t, (d t).val x :=
  (auxiliaryPartition C ρ hρ W k).geomEquiv_apply _ d x

/-- Stability can be checked separately at the distinct central origins. -/
theorem stable_sum_iff (d : ∀ t : origins C, auxiliaryOver S W k {t.val}) :
    (∀ f : (aux S W).tests, (∀ p, stable S W k T p f = 0) →
      (auxiliarySum C ρ hρ W k d).val ((upstairs S W k).proj f) = 0) ↔
    ∀ t, ∀ f : (aux S W).tests, (∀ p, stable S W k T p f = 0) →
      (d t).val ((upstairs S W k).proj f) = 0 := by
  let _ := (finite C ρ).fintype
  let e := index C ρ hρ E.downstairs.isConnectedReductive
  let B := target C ρ hρ W E
  have he (i : parameters C ρ) : B.piece i = {(e.symm i).val} := by
    have h : B.piece (e (e.symm i)) = {(e.symm i).val} := piece C ρ hρ W E _
    rwa [e.apply_symm_apply] at h
  let a : ∀ i : parameters C ρ, auxiliaryOver S W k (B.piece i) :=
    fun i => ⟨(d (e.symm i)).val, by rw [he]; exact (d _).prop⟩
  have ha : auxiliarySum C ρ hρ W k d = B.auxiliarySum k a := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    rw [auxiliarySum_apply, TargetFibers.auxiliarySum_apply]
    exact (e.symm.sum_comp (fun t => (d t).val x)).symm
  rw [ha, B.stable_sum_iff k T a]
  constructor
  · intro h t
    obtain ⟨i, rfl⟩ := e.symm.surjective t
    exact h i
  · exact fun h i => h (e.symm i)

end Target
end CentralFamily
end Langlands.Endoscopy.GeometricTransfer
