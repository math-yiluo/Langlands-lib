import Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
import Langlands.Endoscopy.GeometricTransfer.ArchCutoff
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction

/-! # Invariant and stable archimedean quotients and support on parameter fibers -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The inverse image of a regular neighborhood condition under a class parameter. -/
def near {X Y : Type*} [TopologicalSpace Y] (r : X → Y) (s : Set Y) : Filter X :=
  comap r (𝓝ˢ s)

section Source
variable [IsAffineHom G.X.hom] (D : SourceData α) (M : Neutral D)
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] (h : SourceConverges D V)

/-- The raw space, normalized twisted orbital forms and topology for the invariant quotient. -/
def invariant : ArchOrbital.{u,u,u} :=
  (ArchTest.source 𝓘(ℝ, V) (rationalPoints G)).orbital measureFrame (source D M V h)

abbrev I := (invariant D M V h).Q

/-- The support condition on the source can be computed on regular orbital germs. -/
theorem invariant_cutoffs (τ : rationalPoints G → P)
    (hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, P) ∞ τ)
    (hi : ∀ (p : Regular α) x, τ ((rationalTwist α).conj x p.val) = τ p.val)
    (s : Set P) (hclosed : IsClosed s) :
    (invariant D M V h).Cutoffs (τ ⁻¹' s) (near (fun p : Regular α => τ p.val) s) := by
  refine ArchTest.Space.cutoffs (ArchTest.source 𝓘(ℝ, V) (rationalPoints G)) measureFrame
    (source D M V h) τ (fun p : Regular α => τ p.val) s hclosed hs.continuous hs
    ArchTest.source_compactImage ArchTest.source_multipliers ?_
  intro p f hf
  have hz : sourceOrbital D p (V := V) f = 0 :=
    orbital_zero (rationalTwist α) p.val D.ω (D.orbit p) f.val (fun x => hf _ (hi p x))
  exact (source_apply D M V h p f).trans (by rw [hz, mul_zero])

end Source

section Stable
variable [IsAffineHom H.X.hom] (S : StableData E)
  (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
  [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] (k : StableConverges S W)
  (R : ∀ p : Regular φ, StableRepresentatives φ p)

/-- The invariant quotient upstairs prior to summation over stable classes. -/
def upstairs : ArchOrbital.{u,u,u} := (aux S W).orbital measureFrame (individual S W k)

/-- The same tests with the stable orbital forms. -/
def stableSpace : ArchOrbital.{u,u,u} := (aux S W).orbital measureFrame (stable S W k R)

abbrev SI := (stableSpace S W k R).Q

/-- Passage to the stable quotient is continuous for the quotient topologies. -/
def stabilize : (upstairs S W k).Q →L[ℂ] SI S W k R :=
  (upstairs S W k).tests.kernel.liftQL (stableSpace S W k R).proj (by
    intro f hf
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (Submodule.mem_iInf _).mpr
    intro p
    change Regular φ at p
    change (aux S W).tests at f
    change stable S W k R p f = 0
    unfold stable
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun q _ => (Submodule.mem_iInf _).mp hf q)

theorem stabilize_surjective : Function.Surjective (stabilize S W k R) := by
  intro y
  obtain ⟨f, rfl⟩ := (stableSpace S W k R).proj_surjective y
  exact ⟨(upstairs S W k).proj f, rfl⟩

/-- A supported invariant distribution kills all tests with zero stable orbital integrals
exactly when it factors uniquely through a supported continuous stable distribution. -/
theorem supported_stable_iff (X : Set (rationalPoints J)) (δ : (upstairs S W k).supported X) :
    (∀ f : (aux S W).tests, (∀ p, stable S W k R p f = 0) →
      δ.val ((upstairs S W k).proj f) = 0) ↔
    ∃! ε : (stableSpace S W k R).supported X, ε.val.comp (stabilize S W k R) = δ.val := by
  constructor
  · intro hz
    let t := δ.val.comp (upstairs S W k).proj
    have ht : (stableSpace S W k R).tests.kernel ≤ t.ker :=
      fun f hf => hz f (fun p => (Submodule.mem_iInf _).mp hf p)
    let ε := (stableSpace S W k R).tests.kernel.liftQL t ht
    have he : ε ∈ (stableSpace S W k R).supported X := fun f hf => δ.property f hf
    refine ⟨⟨ε, he⟩, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro x
      obtain ⟨f, rfl⟩ := (upstairs S W k).proj_surjective x
      rfl
    · intro d hd
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro y
      obtain ⟨f, rfl⟩ := (stableSpace S W k R).proj_surjective y
      exact DFunLike.congr_fun hd ((upstairs S W k).proj f)
  · rintro ⟨ε, he, -⟩ f hf
    have hz : (stableSpace S W k R).proj f = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.mem_iInf _).mpr hf)
    rw [← he]
    change ε.val ((stableSpace S W k R).proj f) = 0
    rw [hz, map_zero]

omit [IsAffineHom H.X.hom] in
/-- The projection is open also for archimedean point groups. -/
theorem project_open (E : Auxiliary θ φ) : IsOpenMap E.project := by
  let : LocallyCompactSpace (rationalPoints J) := rationalPoint_locallyCompactSpace F J
  let : T2Space (rationalPoints H) := rationalPoint_t2Space F H
  let : LocallyCompactSpace (rationalPoints H) := rationalPoint_locallyCompactSpace F H
  exact MonoidHom.isOpenMap_of_sigmaCompact E.project E.project_surjective E.continuous_project

omit [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] [IsAffineHom H.X.hom] in
theorem aux_compactImage : (aux S W).CompactImage := by
  let : T2Space (rationalPoints H) := rationalPoint_t2Space F H
  apply ArchTest.auxiliary_compactImage _ _ E.continuous_project (project_open E) E.project_surjective
  intro x y hxy
  have hm : y * x⁻¹ ∈ E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  rw [E.project_ker] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, by rw [hc, inv_mul_cancel_right]⟩

omit [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] in
theorem aux_multipliers : (aux S W).Multipliers := by
  apply ArchTest.auxiliary_multipliers
  intro c x
  have hc : E.project (E.includeCenter c) = 1 := by
    rw [← MonoidHom.mem_ker, E.project_ker]
    exact ⟨c, rfl⟩
  rw [map_mul, hc, one_mul]

omit [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] in
theorem individual_zero (p : Regular φ) (f : (aux S W).tests)
    (hf : ∀ x, f.val ((rationalTwist φ).conj x p.val) = 0) : individual S W k p f = 0 := by
  change (Real.sqrt (absF (movingDet (adjointDifferential θ (E.project p.val)))) : ℂ) *
    orbital (rationalTwist φ) p.val le_rfl (S.orbit p) 1 f.val = 0
  rw [orbital_zero _ _ _ _ _ hf, mul_zero]

/-- The entire stable sum depends only on a single parameter fiber. -/
theorem stable_cutoffs (τ : rationalPoints H → P) (hc : Continuous τ)
    (hs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, P) ∞ (τ ∘ E.project))
    (hi : ∀ (p : Regular φ) x, τ ((rationalTwist θ).conj x (E.project p.val)) = τ (E.project p.val))
    (hg : ∀ p q : Regular φ, geometricConjugate φ p.val q.val → τ (E.project q.val) = τ (E.project p.val))
    (s : Set P) (hclosed : IsClosed s) :
    (stableSpace S W k R).Cutoffs ((τ ∘ E.project) ⁻¹' s)
      (near (fun p : Regular φ => τ (E.project p.val)) s) := by
  refine ArchTest.Space.cutoffs (aux S W) measureFrame (stable S W k R) τ
    (fun p : Regular φ => τ (E.project p.val)) s hclosed hc hs
    (aux_compactImage S W) (aux_multipliers S W) ?_
  intro p f hf
  rw [stable, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun q hq => individual_zero S W k q f fun x => hf _ ?_
  rw [E.project_conj, hi q, hg p q ((R p).stable q hq)]

/-- Determination at a dense set of regular indices is local in the parameter. -/
theorem stable_detects {Y : Type*} [TopologicalSpace Y]
    (r : Regular φ → Y) (hr : Continuous r) (s : Set Y)
    (hc : ∀ f, Continuous (fun p => stable S W k R p f))
    (U : Set (Regular φ)) (hu : Dense U) :
    Detects (stableSpace S W k R).tests (near r s) U := by
  intro q hq
  obtain ⟨f, rfl⟩ := (stableSpace S W k R).proj_surjective q
  obtain ⟨L, hL, hLU⟩ := mem_comap.mp hq
  obtain ⟨O, hO, hOs, hOL⟩ := mem_nhdsSet_iff_exists.mp hL
  have hz : (r ⁻¹' O) ∩ U ⊆ {i | stable S W k R i f = 0} :=
    fun _ hi => hLU (hOL hi.1) hi.2
  exact mem_comap.mpr ⟨O, hO.mem_nhdsSet.mpr hOs,
    (hu.open_subset_closure_inter (hO.preimage hr)).trans
      (closure_minimal hz (isClosed_eq (hc f) continuous_const))⟩

end Stable
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
