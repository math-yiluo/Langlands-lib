import Langlands.Endoscopy.GeometricTransfer.ArchOrbitLimits
import Langlands.Endoscopy.GeometricTransfer.ArchSupport
import Langlands.Endoscopy.GeometricTransfer.CharacteristicSupport
import Langlands.Endoscopy.SimultaneousTransfer.OrbitFactors

/-! # Prescribed semisimple support from limits of invariant parameters -/

noncomputable section
open Filter Set CategoryTheory AlgebraicGeometry MeasureTheory
open scoped Topology Manifold ContDiff CategoryTheory.MonObj

namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer
universe u v w

variable {P : Type w} [TopologicalSpace P] {s : Set P}

namespace ArchTest.Space
variable [T2Space P] {B : Type*} [TopologicalSpace B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {p : G → B} {J : Type v} {V : Space I G p} {D : J → V.tests →ₗ[ℂ] ℂ}

/-- It suffices that the row parameters approach the prescribed set. -/
theorem over_of_parameter (hc : V.CompactImage) {τ : B → P} (hτ : Continuous τ)
    {r : J → P} (hd : ∀ j f, (∀ x, τ (p x) = r j → f.val x = 0) → D j f = 0)
    {l : HaarFrame.{u}} (L : (V.orbital l D).Ray)
    (ht : Tendsto (fun t => r (L.point t)) (𝓝[>] 0) (𝓝ˢ s)) :
    L.Over (p ⁻¹' (τ ⁻¹' s)) := by
  intro f hf
  change Disjoint (tsupport (f.val : G → ℂ)) (p ⁻¹' (τ ⁻¹' s)) at hf
  have hK : (τ '' (p '' tsupport f.val))ᶜ ∈ 𝓝ˢ s := by
    apply ((hc f).image hτ).isClosed.isOpen_compl.mem_nhdsSet.mpr
    rintro _ hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact disjoint_left.mp hf hx hy
  filter_upwards [ht hK] with t h
  apply hd
  intro x hx
  by_contra hn
  exact h ⟨p x, ⟨x, subset_tsupport _ hn, rfl⟩, hx⟩

end ArchTest.Space

namespace ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Transfer.Archimedean Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

/-- A continuous geometric invariant cutting out the prescribed semisimple support. -/
structure SupportParameter (α : G ≅ G) (O : Set (rationalPoints G))
    (τ : rationalPoints G → P) (s : Set P) : Prop where
  continuous : Continuous τ
  geometric : ∀ {x y}, geometricConjugate α x y → τ y = τ x
  fiber : τ ⁻¹' s = overSemisimple α O

namespace SupportParameter

section
variable {O : Set (rationalPoints G)} {τ : rationalPoints G → P}

theorem of_jordan (hc : Continuous τ) (hi : ∀ {x y}, geometricConjugate α x y → τ y = τ x)
    (hj : JordanParameter α τ)
    (ho : ∀ x, TwistedSemisimple α x → (x ∈ O ↔ τ x ∈ s)) :
    SupportParameter α O τ s :=
  ⟨hc, hi, hj.preimage ho⟩

variable [IsAffineHom G.X.hom]

theorem central (c : CentralChart α) :
    SupportParameter α {c.base} c.characteristic {c.characteristic c.base} :=
  ⟨c.continuous, fun h => c.geometric h, c.fiber⟩

theorem central_finite (c : CentralChart α) {n : ℕ} (ρ : MatrixRepresentation G (Fin n))
    (hρ : IsClosedSubgroup ρ) :
    SupportParameter α {c.base} (c.coordinates ρ) {0} :=
  ⟨c.coordinates_continuous ρ, fun h => c.coordinates_geometric ρ h, c.coordinates_fiber ρ hρ⟩

variable [LocallyOfFiniteType G.X.hom] (A : SupportParameter α O τ s)
  (D : SourceData α) (M : Neutral D)
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] (h : SourceConverges D V)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
include A in
theorem conj (x g : rationalPoints G) :
    τ ((rationalTwist α).conj g x) = τ x := by
  apply A.geometric
  exact (StableRepresentatives.geometricConjugate_iff _ _ _).mpr
    ⟨_, (StableRepresentatives.conj_ext _ _ _).symm⟩

variable [T2Space P]

include A in
theorem invariant_over (L : (invariant D M V h).Ray)
    (ht : Tendsto (fun t => τ (L.point t : Regular α).val) (𝓝[>] 0) (𝓝ˢ s)) :
    L.Over (overSemisimple α O) := by
  rw [← A.fiber]
  refine ArchTest.Space.over_of_parameter ArchTest.source_compactImage A.continuous
    (r := fun p : Regular α => τ p.val) ?_ L ht
  intro p f hf
  have hz : sourceOrbital D p (V := V) f = 0 :=
    orbital_zero (rationalTwist α) p.val D.ω (D.orbit p) f.val (fun x => hf _ (A.conj _ x))
  exact (source_apply D M V h p f).trans (by rw [hz, mul_zero])

include A in
theorem read_source (R : OrbitRepresentatives α O) (L : (invariant D M V h).Ray)
    (ht : Tendsto (fun t => τ (L.point t : Regular α).val) (𝓝[>] 0) (𝓝ˢ s)) (n : ℕ) :
    L.read n ∈ sourceOver D M V h O := by
  rw [sourceOver_eq D M V h R]
  exact L.supported (A.invariant_over D M V h L ht) n

end

section
variable [T2Space P] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [IsAffineHom H.X.hom] {O : Set (rationalPoints H)} {τ : rationalPoints H → P}
  (A : SupportParameter θ O τ s) (S : StableData E)
  (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
  [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] (k : StableConverges S W)
  (T : ∀ p : Regular φ, StableRepresentatives φ p)

include A in
theorem auxiliary_over (L : (upstairs S W k).Ray)
    (ht : Tendsto (fun t => τ (E.project (L.point t : Regular φ).val)) (𝓝[>] 0) (𝓝ˢ s)) :
    L.Over (E.project ⁻¹' overSemisimple θ O) := by
  rw [← A.fiber]
  refine ArchTest.Space.over_of_parameter (aux_compactImage S W) A.continuous
    (r := fun p : Regular φ => τ (E.project p.val)) ?_ L ht
  intro p f hf
  refine individual_zero S W k p f fun x => hf _ ?_
  rw [E.project_conj, A.conj]

include A in
theorem read_auxiliary (R : OrbitRepresentatives θ O) (L : (upstairs S W k).Ray)
    (ht : Tendsto (fun t => τ (E.project (L.point t : Regular φ).val)) (𝓝[>] 0) (𝓝ˢ s))
    (n : ℕ) : L.read n ∈ auxiliaryOver S W k O := by
  rw [auxiliaryOver_eq S W k R]
  exact L.supported (A.auxiliary_over S W k L ht) n

include A in
theorem stable_over (L : (stableSpace S W k T).Ray)
    (ht : Tendsto (fun t => τ (E.project (L.point t : Regular φ).val)) (𝓝[>] 0) (𝓝ˢ s)) :
    L.Over (E.project ⁻¹' overSemisimple θ O) := by
  rw [← A.fiber]
  refine ArchTest.Space.over_of_parameter (aux_compactImage S W) A.continuous
    (r := fun p : Regular φ => τ (E.project p.val)) ?_ L ht
  intro p f hf
  rw [stable, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun q hq => individual_zero S W k q f fun x => hf _ ?_
  rw [E.project_conj, A.conj, A.geometric (E.geometric_project ((T p).stable q hq))]

include A in
theorem read_stable (L : (stableSpace S W k T).Ray)
    (ht : Tendsto (fun t => τ (E.project (L.point t : Regular φ).val)) (𝓝[>] 0) (𝓝ˢ s))
    (n : ℕ) : L.read n ∈ stableOver S W k T O :=
  L.supported (A.stable_over S W k T L ht) n

end
end SupportParameter
end ArchIntegrals
end Langlands.Endoscopy.GeometricTransfer
