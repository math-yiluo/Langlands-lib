import Langlands.Endoscopy.SimultaneousTransfer.NormBound
import Langlands.Endoscopy.SimultaneousTransfer.PinnedNorm
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleSlice
import Langlands.Endoscopy.SimultaneousTransfer.SliceStabilizer
import Langlands.Endoscopy.SimultaneousTransfer.BoundaryTransfer

/-! # Uniform compact representatives within the strong locus -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open StableRepresentatives
open scoped PointInstances
open private NormData.normalized_conj NormData.place from Langlands.Endoscopy.SimultaneousTransfer.NormBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace NormData
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormData α θ)
local notation "K" => AlgebraicClosure F
local notation "GK" => baseChanged F (AlgebraicClosure F) G
local notation "HK" => baseChanged F (AlgebraicClosure F) H
local notation "up" => rationalExtend F (AlgebraicClosure F) H
local notation "src" => rationalExtend F (AlgebraicClosure F) G
local notation "BC" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))

/-- Normalized target point in coordinates given by a fixed geometric conjugator. -/
def targetCoordinate (a : rationalPoints HK) (x : rationalPoints H) : rationalPoints HK :=
  a * N.normalizedTarget x * a⁻¹

theorem strong_of_coordinate (a : rationalPoints HK) (x : rationalPoints H)
    (h : N.chart.Strong (N.targetCoordinate a x * N.chart.e')) : N.Strong x := by
  obtain ⟨p, ⟨t, z, y, hz, hy⟩, hp⟩ := h
  have he : (twistK θ).conj a (N.targetCoordinate a x * N.chart.e') = up x := by
    apply mul_right_cancel (b := N.chart.e'⁻¹)
    rw [NormData.normalized_conj N, mul_inv_cancel_right, targetCoordinate, normalizedTarget]
    group
  rw [rationalExtend_eq_baseChangeBasePoint] at he
  exact ⟨p, ⟨t, z, y * a, hz, by rw [TwistedSpace.conj_mul, hy]; exact he⟩, hp⟩

variable [CharZero F]

private theorem pinned_coordinate {x : rationalPoints H} {p : rationalPoints G}
    (hr : N.Related x p) (g : rationalPoints H) (a : rationalPoints HK)
    (ha : N.targetCoordinate a ((rationalTwist θ).conj g x) ∈ N.chart.targetT.range) :
    N.targetCoordinate a ((rationalTwist θ).conj g x) ∈ N.chart.pinnedNorm (src p) := by
  have h : N.chart.Related (up x) (src p) := by
    rw [rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint]
    exact hr
  obtain ⟨t, z, y, hz, hy⟩ := h
  have he : N.targetCoordinate a ((rationalTwist θ).conj g x) =
      (a * (up g)⁻¹ * y⁻¹) * N.chart.targetT (N.chart.ξPoints t) * (a * (up g)⁻¹ * y⁻¹)⁻¹ := by
    unfold targetCoordinate normalizedTarget
    rw [conj_ext, NormData.normalized_conj N, ← hy, NormData.normalized_conj N, mul_inv_cancel_right]
    group
  rw [he] at ha ⊢
  exact N.chart.conjugate_pinnedNorm N.weyl (N.chart.mem_pinnedNorm.mpr ⟨t, z, hz, rfl⟩) _ ha

variable [LocallyOfFiniteType H.X.hom]

omit [CharZero F] in
private theorem into_pinned {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T.toGrp ⟶ H) (hj : IsMaximalTorus j) :
    ∃ a : rationalPoints HK, ∀ b ∈ (rationalPoints.map ((BC).map j)).range,
      a * b * a⁻¹ ∈ N.chart.targetT.range := by
  have : LocallyOfFiniteType (HK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd H.X.hom (baseMap F K))
    infer_instance
  have : ConnectedSpace (HK).X.left := N.chart.Q.isConnectedReductive.connectedSpace
  have : Smooth (HK).X.hom := N.chart.Q.isConnectedReductive.smooth
  let TK := (CommGroupScheme.baseChange (baseMap F K)).obj T
  obtain ⟨M, i, hi, f, hf⟩ := exists_maximalTorus_extension_of_finiteType HK (T := TK)
    ((BC).map j) hj.1.baseChange (hj.2.1.baseChange _)
  obtain ⟨a, e, he⟩ := maximalTorusConjugacy K HK M N.chart.Q.torus i N.chart.Q.inclusion hi
    N.chart.Q.isMaximalTorus
  refine ⟨a, ?_⟩
  rintro _ ⟨z, rfl⟩
  refine ⟨rationalPoints.map (f ≫ CommGroupScheme.groupHom e.hom) z, ?_⟩
  rw [NormChart.targetT, rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
    ← Grp.comp_hom_hom, Category.assoc, ← he, ← Category.assoc, hf,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A finite choice of target coordinates suffices after rational twisted conjugation. -/
theorem finite_coordinates (hH : IsConnectedReductive H) :
    ∃ (n : ℕ) (a : Fin n → rationalPoints HK), ∀ x, N.Strong x →
      ∃ (g : rationalPoints H) (i : Fin n),
        N.targetCoordinate (a i) ((rationalTwist θ).conj g x) ∈ N.chart.targetT.range := by
  obtain ⟨n, T, j, hj, cover⟩ := maximalTorusRationalConjugacyFiniteness F H hH
  choose a ha using fun i => N.into_pinned (j i) (hj i)
  refine ⟨n, a, ?_⟩
  intro x hx
  obtain ⟨g, i, hi⟩ := NormData.place N j cover hx
  exact ⟨g, i, ha i _ hi⟩

variable [IsAffine H.X.left] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Every sufficiently nearby strong match has a rational representative in
one compact subset of the strong locus. -/
theorem compact_near (hα : FiniteGeometricOuterOrder α) (hG : IsConnectedReductive G)
    (hH : IsConnectedReductive H) {p : rationalPoints G} (m : RegularModel α p) :
    ∃ C : Set (rationalPoints H), IsCompact C ∧ C ⊆ N.strongLocus ∧
      ∀ᶠ q in 𝓝 p, ∀ x, N.Strong x → N.Related x q → ∃ g, (rationalTwist θ).conj g x ∈ C := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  have : NonarchimedeanRing F := by
    convert! ValuativeRel.nonarchimedeanRing F using 1
    exact Valuation.toTopologicalSpace_eq (ValuativeRel.valuation F)
  let := spectralNorm.normedField F K
  let := spectralNorm.normedAlgebra F K
  have : IsAffine (GK).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback G.X.hom (baseMap F K))
    infer_instance
  have : IsAffine (HK).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback H.X.hom (baseMap F K))
    infer_instance
  have : LocallyOfFiniteType (GK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F K))
    infer_instance
  have : LocallyOfFiniteType (HK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd H.X.hom (baseMap F K))
    infer_instance
  let : TopologicalSpace (rationalPoints GK) := rationalPointTopology K (GK).X
  let : TopologicalSpace (rationalPoints HK) := rationalPointTopology K (HK).X
  have := rationalPoint_isTopologicalGroup K HK
  have hsrc : Continuous src := (RegularSlice.closed_extend (J := G)
    (algebraMap_isometry F K).isClosedEmbedding).continuous
  have hw : IsClosedEmbedding N.normalizedTarget :=
    (Homeomorph.mulRight N.chart.e'⁻¹).isClosedEmbedding.comp
    (RegularSlice.closed_extend (J := H) (algebraMap_isometry F K).isClosedEmbedding)
  obtain ⟨U, hu, hsub, hc⟩ := local_compact_nhds (RegularSlice.geometricStabilizer_near hG hα m)
  have hclosed : IsClosed (↑((rationalTwist α).centralizer p) : Set (rationalPoints G)) := by
    have h : Continuous fun x => (rationalTwist α).conj x p := by
      change Continuous fun x : rationalPoints G => x⁻¹ * p * rationalPoints.map α.hom x
      exact (continuous_inv.mul continuous_const).mul (continuous_rationalPointMap F α.hom.hom.hom)
    exact isClosed_eq h continuous_const
  have mp : Nonempty (RegularModel ((BC).mapIso α) (src p)) := by
    rw [rationalExtend_eq_baseChangeBasePoint]
    exact m.geometric
  obtain ⟨C, hC, hS, hB⟩ := N.chart.compact_pinnedNorm N.weyl mp.some
    (N.chart.pinnedNorm_finite hα _) ((hc.inter_right hclosed).image hsrc) (by
      rintro _ ⟨u, ⟨_, h⟩, rfl⟩
      change (twistK α).conj _ _ = _
      rw [← conj_ext, show (rationalTwist α).conj u p = p from h]) (by
      rintro _ ⟨u, ⟨h, hz⟩, rfl⟩
      rw [← map_mul]
      exact hsub h hz)
  obtain ⟨n, a, ha⟩ := N.finite_coordinates hH
  have hw' (i : Fin n) : IsClosedEmbedding (N.targetCoordinate (a i)) :=
    (Homeomorph.mulRight (a i)⁻¹).isClosedEmbedding.comp
      ((Homeomorph.mulLeft (a i)).isClosedEmbedding.comp hw)
  refine ⟨_, isCompact_iUnion (fun i => (hw' i).isCompact_preimage hC), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact N.strong_of_coordinate (a i) x (hS _ hi)
  · filter_upwards [m.toSemisimpleModel.near hG hα hu] with q hq
    obtain ⟨u, h, hz, z, rfl⟩ := hq
    intro x hx hr
    have hr' := hr.source_of_conj (g := z) rfl
    obtain ⟨mq⟩ := NormData.model_of_strong_related hx hr'
    have m' : Nonempty (RegularModel ((BC).mapIso α) (src (u * p))) := by
      rw [rationalExtend_eq_baseChangeBasePoint]
      exact mq.geometric
    obtain ⟨g, i, hi⟩ := ha x hx
    have hp := N.pinned_coordinate hr' g (a i) hi
    rw [map_mul] at m' hp
    exact ⟨g, Set.mem_iUnion.mpr ⟨i, hB (src u) ⟨u, ⟨h, hz⟩, rfl⟩ m'.some hp⟩⟩

/-- Strong matches over a compact set of regular source points have compact
rational representatives inside the strong locus. -/
theorem compact_regular (hα : FiniteGeometricOuterOrder α) (hG : IsConnectedReductive G)
    (hH : IsConnectedReductive H) {S : Set (rationalPoints G)} (hc : IsCompact S)
    (hs : ∀ p ∈ S, Nonempty (RegularModel α p)) :
    ∃ C : Set (rationalPoints H), IsCompact C ∧ C ⊆ N.strongLocus ∧
      ∀ p ∈ S, ∀ x, N.Strong x → N.Related x p → ∃ g, (rationalTwist θ).conj g x ∈ C := by
  choose C hC hS hB using fun p : S => N.compact_near hα hG hH (hs p.val p.property).some
  obtain ⟨t, ht⟩ := hc.elim_nhds_subcover'
    (fun p h => {q | ∀ x, N.Strong x → N.Related x q →
      ∃ g, (rationalTwist θ).conj g x ∈ C ⟨p, h⟩}) (fun p h => hB ⟨p, h⟩)
  refine ⟨_, isCompact_iUnion (fun i : t => hC i.val), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hS i.val hi
  · intro p hp x hx hr
    obtain ⟨i, hi, hb⟩ := Set.mem_iUnion₂.mp (ht hp)
    obtain ⟨g, hg⟩ := hb x hx hr
    exact ⟨g, Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hg⟩⟩

end NormData

namespace LocalMatching
open Langlands.HarmonicAnalysis
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y) (f : SchwartzBruhat (rationalPoints X.G))

/-- Source support in the regular locus rules out escape of nonzero rows
to the singular boundary. -/
theorem compactRows_regular (hf : ∀ p, f p ≠ 0 → Nonempty (RegularModel X.α p)) :
    A.CompactRows f := by
  have hc : IsClosed (Function.support f) :=
    isClosed_compl_iff.mpr (f.locallyConstant.isClopen_fiber 0).isOpen
  have hs : IsCompact (Function.support f) :=
    (show IsCompact (tsupport f) from f.hasCompactSupport).of_isClosed_subset hc (subset_tsupport f)
  obtain ⟨C, hC, hS, hB⟩ := A.N.compact_regular X.D.finiteOrder X.D.reductive
    Y.E.downstairs.isConnectedReductive hs hf
  apply A.compactRows_of_projected f hC hS
  intro d hd
  obtain ⟨p, hp, hr⟩ := A.supported_match f d hd
  obtain ⟨g, hg⟩ := hB p hp _ d.property hr
  exact ⟨_, hg, (A.mem_projectedClass d _).mpr
    ((geometricConjugate_iff Y.θ _ _).mpr ⟨_, (conj_ext Y.θ g _).symm⟩)⟩

/-- Transfer of regular source tests assuming slice variation of the matching data. -/
theorem transfer_regular (var : A.SliceVariation)
    (hf : ∀ p, f p ≠ 0 → Nonempty (RegularModel X.α p)) :
    ∃ g : Y.tests.Test, (∀ y, g.val y ≠ 0 → Y.E.project y ∈ A.N.strongLocus) ∧
      ∀ d : A.N.rows Y.E, Y.tests.orbital d.val g = A.rows.row d f :=
  A.transfer_compact f var (A.compactRows_regular f hf)

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
