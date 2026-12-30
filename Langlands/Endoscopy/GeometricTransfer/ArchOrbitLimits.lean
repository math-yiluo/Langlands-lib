import Langlands.Endoscopy.GeometricTransfer.ArchRay
import Langlands.Endoscopy.GeometricTransfer.ArchQuotients

/-! # Supports of orbital coefficients from limits of the orbit relation -/

noncomputable section
open Filter Set CategoryTheory AlgebraicGeometry MeasureTheory
open scoped Topology Manifold ContDiff CategoryTheory.MonObj
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer
universe u v w

namespace ArchOrbital.Ray
variable {A : ArchOrbital.{u,v,w}} {S T : Set A.X} {L : A.Ray}

theorem Over.mono (h : L.Over S) (hst : S ⊆ T) : L.Over T :=
  fun f hf => h f (Disjoint.mono_right hst hf)

end ArchOrbital.Ray

namespace ArchTest
variable {B : Type*} [TopologicalSpace B]

/-- Points obtained over `s` by closing a relation between the base of an
orbital integral and the points visited by its integrand. -/
def orbitLimits (U : Set (B × B)) (s : Set B) : Set B :=
  {b | ∃ a ∈ s, (a, b) ∈ closure U}

variable {s : Set B} {U : Set (B × B)}

theorem orbitLimits_closed (hs : IsCompact s) : IsClosed (orbitLimits U s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro b hb
  have hn : s ×ˢ {b} ⊆ (closure U)ᶜ := by
    rintro ⟨a, b'⟩ ⟨ha, h⟩ hu
    obtain rfl : b' = b := h
    exact hb ⟨a, ha, hu⟩
  obtain ⟨V, W, _, ho, hv, hw, hd⟩ := generalized_tube_lemma hs isCompact_singleton
    isClosed_closure.isOpen_compl hn
  exact mem_of_superset (ho.mem_nhds (hw rfl)) fun _ h ⟨a, ha, hu⟩ => hd ⟨hv ha, h⟩ hu

/-- Any continuous invariant with Hausdorff target restricts the limit support. -/
theorem orbitLimits_subset {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {τ : B → Y} (hc : Continuous τ) (hi : ∀ a b, (a, b) ∈ U → τ b = τ a) :
    orbitLimits U s ⊆ τ ⁻¹' (τ '' s) := by
  have h : closure U ⊆ {p : B × B | τ p.2 = τ p.1} :=
    closure_minimal (fun p hp => hi _ _ hp)
      (isClosed_eq (hc.comp continuous_snd) (hc.comp continuous_fst))
  rintro b ⟨a, ha, hab⟩
  have he : τ b = τ a := h hab
  exact ⟨a, ha, he.symm⟩

namespace Space
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {p : G → B} {J : Type v} (V : Space I G p)

/-- Each row only sees test values over the given relation at its base point. -/
def OnRelation (U : Set (B × B)) (r : J → B) (D : J → V.tests →ₗ[ℂ] ℂ) : Prop :=
  ∀ j f, (∀ x, (r j, p x) ∈ U → f.val x = 0) → D j f = 0

variable {V} {r : J → B} {D : J → V.tests →ₗ[ℂ] ℂ}

omit [Group G] [LieGroup I ∞ G] in
theorem OnRelation.avoids (h : V.OnRelation U r D) (hc : V.CompactImage) (hs : IsCompact s)
    (f : V.tests) (hf : Disjoint (tsupport f.val) (p ⁻¹' orbitLimits U s)) :
    ∀ᶠ j in comap r (𝓝ˢ s), D j f = 0 := by
  have hn : s ×ˢ (p '' tsupport f.val) ⊆ (closure U)ᶜ := by
    rintro ⟨a, b⟩ ⟨ha, x, hx, rfl⟩ hu
    exact disjoint_left.mp hf hx ⟨a, ha, hu⟩
  obtain ⟨V', W, ho, _, hv, hw, hd⟩ := generalized_tube_lemma hs (hc f)
    isClosed_closure.isOpen_compl hn
  refine mem_comap.mpr ⟨V', ho.mem_nhdsSet.mpr hv, fun j hj => h j f ?_⟩
  intro x hx
  by_contra he
  exact hd (a := (r j, p x)) ⟨hj, hw ⟨x, subset_tsupport _ he, rfl⟩⟩ (subset_closure hx)

theorem OnRelation.over (h : V.OnRelation U r D) (hc : V.CompactImage) (hs : IsCompact s)
    {l : HaarFrame.{u}} (L : (V.orbital l D).Ray)
    (ht : Tendsto (fun t => r (L.point t)) (𝓝[>] 0) (𝓝ˢ s)) :
    L.Over (p ⁻¹' orbitLimits U s) := by
  have hL : Tendsto L.point (𝓝[>] 0) (comap r (𝓝ˢ s)) := tendsto_comap_iff.mpr ht
  exact fun f hf => hL.eventually (h.avoids hc hs f hf)

end Space
end ArchTest

namespace ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open ArchTest (orbitLimits source_compactImage)
open Transfer.Archimedean Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

/-- Pairs of a regular element and a point on its rational twisted orbit. -/
def invariantRelation (α : G ≅ G) : Set (rationalPoints G × rationalPoints G) :=
  {z | ∃ (p : Regular α) (x : rationalPoints G), z = (p.val, (rationalTwist α).conj x p.val)}

theorem invariant_over [IsAffineHom G.X.hom] (D : SourceData α) (M : Neutral D)
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
    [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] (h : SourceConverges D V)
    (L : (invariant D M V h).Ray) {s : Set (rationalPoints G)} (hs : IsCompact s)
    (ht : Tendsto (fun t => (L.point t : Regular α).val) (𝓝[>] 0) (𝓝ˢ s)) :
    L.Over (orbitLimits (invariantRelation α) s) := by
  have hd : (ArchTest.source 𝓘(ℝ, V) (rationalPoints G)).OnRelation (invariantRelation α)
      (fun p : Regular α => p.val) (source D M V h) := by
    intro p f hf
    have hz : sourceOrbital D p (V := V) f = 0 :=
      orbital_zero (rationalTwist α) p.val D.ω (D.orbit p) f.val
        (fun x => hf _ ⟨p, x, rfl⟩)
    exact (source_apply D M V h p f).trans (by rw [hz, mul_zero])
  exact hd.over source_compactImage hs (l := measureFrame) L ht

/-- Downstairs relation for stable sums. Either lift may vary and the second
lift may be any regular geometric conjugate followed by rational conjugation. -/
def stableRelation (E : Auxiliary θ φ) : Set (rationalPoints H × rationalPoints H) :=
  {z | ∃ (p q : Regular φ) (x : rationalPoints J), geometricConjugate φ p.val q.val ∧
    z = (E.project p.val, E.project ((rationalTwist φ).conj x q.val))}

theorem stable_over [IsAffineHom H.X.hom] (S : StableData E)
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
    [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] (k : StableConverges S W)
    (R : ∀ p : Regular φ, StableRepresentatives φ p) (L : (stableSpace S W k R).Ray)
    {s : Set (rationalPoints H)} (hs : IsCompact s)
    (ht : Tendsto (fun t => E.project (L.point t : Regular φ).val) (𝓝[>] 0) (𝓝ˢ s)) :
    L.Over (E.project ⁻¹' orbitLimits (stableRelation E) s) := by
  have hd : (aux S W).OnRelation (stableRelation E) (fun p : Regular φ => E.project p.val)
      (stable S W k R) := by
    intro p f hf
    rw [stable, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun q hq => individual_zero S W k q f fun x =>
      hf _ ⟨p, q, x, (R p).stable q hq, rfl⟩
  exact hd.over (aux_compactImage S W) hs (l := measureFrame) L ht

end ArchIntegrals
end Langlands.Endoscopy.GeometricTransfer
