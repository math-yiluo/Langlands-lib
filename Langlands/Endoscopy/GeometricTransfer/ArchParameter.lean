import Langlands.Endoscopy.GeometricTransfer.ArchQuotients

/-! # Smooth parameter multipliers on orbital quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer
universe u v w
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A parameter centered on the prescribed support. Regular germs are taken
as the parameter tends to zero, and all smooth parameter multipliers act on
the orbital quotient. -/
structure ArchOrbital.SmoothParameter (A : ArchOrbital.{u,v,w}) (S : Set A.X)
    (r : A.tests.Index → P) : Prop where
  cut : A.Cutoffs S (comap r (𝓝 0))
  multiply : ∀ m : P → ℂ, ContDiff ℝ ∞ m → ∀ x : A.Q,
    ∃ y : A.Q, ∀ i, A.tests.eval i y = m (r i) * A.tests.eval i x

variable [FiniteDimensional ℝ P]

namespace ArchTest.Space
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {B : Type*} [TopologicalSpace B] {p : G → B} {J : Type v}

theorem smoothParameter (V : Space I G p) (l : HaarFrame.{u}) (D : J → V.tests →ₗ[ℂ] ℂ)
    (τ : B → P) (r : J → P) (hτ : Continuous τ) (hτs : ContMDiff I 𝓘(ℝ, P) ∞ (τ ∘ p))
    (hc : V.CompactImage) (hm : V.Multipliers) (hd : V.OnFibers τ r D) :
    (V.orbital l D).SmoothParameter ((τ ∘ p) ⁻¹' {0}) r where
  cut := by
    simpa only [nhdsSet_singleton] using
      V.cutoffs l D τ r {0} isClosed_singleton hτ hτs hc hm hd
  multiply m hs x := by
    obtain ⟨f, rfl⟩ := (V.orbital l D).proj_surjective x
    change V.tests at f
    let g : V.tests := ⟨_, hm (m ∘ τ) (hs.contMDiff.comp hτs) f⟩
    refine ⟨(V.orbital l D).proj g, fun i => ?_⟩
    have hz := hd i (g - m (r i) • f) (by
      intro a ha
      change m (τ (p a)) * f.val a - m (r i) * f.val a = 0
      rw [ha, sub_self])
    rw [map_sub, map_smul, sub_eq_zero] at hz
    exact hz

end ArchTest.Space

namespace ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Transfer.Archimedean Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

theorem invariant_parameter [IsAffineHom G.X.hom] (D : SourceData α) (M : Neutral D)
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
    [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] (h : SourceConverges D V)
    (τ : rationalPoints G → P) (hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, P) ∞ τ)
    (hi : ∀ (p : Regular α) x, τ ((rationalTwist α).conj x p.val) = τ p.val) :
    (invariant D M V h).SmoothParameter (τ ⁻¹' {0}) (fun p : Regular α => τ p.val) := by
  refine ArchTest.Space.smoothParameter (ArchTest.source 𝓘(ℝ, V) (rationalPoints G)) measureFrame
    (source D M V h) τ (fun p : Regular α => τ p.val) hs.continuous hs
    ArchTest.source_compactImage ArchTest.source_multipliers ?_
  intro p f hf
  have hz : sourceOrbital D p (V := V) f = 0 :=
    orbital_zero (rationalTwist α) p.val D.ω (D.orbit p) f.val (fun x => hf _ (hi p x))
  exact (source_apply D M V h p f).trans (by rw [hz, mul_zero])

variable [IsAffineHom H.X.hom] (S : StableData E)
  (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
  [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] (k : StableConverges S W)
  (R : ∀ p : Regular φ, StableRepresentatives φ p)
  (τ : rationalPoints H → P) (hc : Continuous τ)
  (hs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, P) ∞ (τ ∘ E.project))
  (hi : ∀ (p : Regular φ) x, τ ((rationalTwist θ).conj x (E.project p.val)) = τ (E.project p.val))

include hc hs hi in
theorem upstairs_parameter : (upstairs S W k).SmoothParameter ((τ ∘ E.project) ⁻¹' {0})
    (fun p : Regular φ => τ (E.project p.val)) := by
  refine ArchTest.Space.smoothParameter (aux S W) measureFrame (individual S W k) τ
    (fun p : Regular φ => τ (E.project p.val)) hc hs (aux_compactImage S W)
    (aux_multipliers S W) ?_
  intro p f hf
  refine individual_zero S W k p f fun x => hf _ ?_
  rw [E.project_conj, hi p]

include hc hs hi in
theorem stable_parameter
    (hg : ∀ p q : Regular φ, geometricConjugate φ p.val q.val → τ (E.project q.val) = τ (E.project p.val)) :
    (stableSpace S W k R).SmoothParameter ((τ ∘ E.project) ⁻¹' {0})
      (fun p : Regular φ => τ (E.project p.val)) := by
  refine ArchTest.Space.smoothParameter (aux S W) measureFrame (stable S W k R) τ
    (fun p : Regular φ => τ (E.project p.val)) hc hs (aux_compactImage S W)
    (aux_multipliers S W) ?_
  intro p f hf
  rw [stable, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun q hq => individual_zero S W k q f fun x => hf _ ?_
  rw [E.project_conj, hi q, hg p q ((R p).stable q hq)]

end ArchIntegrals
end Langlands.Endoscopy.GeometricTransfer
