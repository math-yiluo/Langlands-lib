import Langlands.Endoscopy.SimultaneousTransfer.RegularNormBound

/-! # Strong compactness for norms in a fixed target coordinate -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open StableRepresentatives
open scoped PointInstances
open private NormData.normalized_conj from Langlands.Endoscopy.SimultaneousTransfer.NormBound
open private NormData.pinned_coordinate NormData.into_pinned from
  Langlands.Endoscopy.SimultaneousTransfer.RegularNormBound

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

variable [CharZero F] [LocallyOfFiniteType H.X.hom]

/-- A fixed geometric coordinate works on a whole translate of the
centralizer of a strong target point. -/
theorem coordinate_at {x : rationalPoints H} (hx : N.Strong x) :
    ∃ a : rationalPoints HK, ∀ y : rationalPoints H,
      y * x⁻¹ ∈ (rationalTwist θ).centralizer x → N.targetCoordinate a y ∈ N.chart.targetT.range := by
  obtain ⟨Z, i, hi, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt θ x).hom
  have hZ := N.target_torus hx hi
  let S : CommGroupScheme (Spec (CommRingCat.of F)) := { Z with comm := hZ.isCommMonObj }
  obtain ⟨M, m, hm, f, hf⟩ := exists_maximalTorus_extension_of_finiteType H (T := S) i hZ hc
  obtain ⟨a, ha⟩ := NormData.into_pinned N m hm
  have hin : (twistK θ).centralizer (up x) ≤ (rationalPoints.map ((BC).map m)).range := by
    intro b hb
    obtain ⟨z, hz⟩ := mem_range_of_fixed hi b ((conj_eq_self_iff θ x _).mp hb)
    refine ⟨rationalPoints.map ((BC).map f) z, ?_⟩
    rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
      ← Grp.comp_hom_hom, ← Functor.map_comp, hf]
    exact hz
  have hbase : up x * N.chart.e'⁻¹ ∈ (twistK θ).centralizer (up x) := by
    change (twistK θ).conj _ _ = _
    apply mul_right_cancel (b := N.chart.e'⁻¹)
    rw [NormData.normalized_conj N, inv_mul_cancel, one_mul]
  refine ⟨a, fun y hy => ha _ (hin ?_)⟩
  have hd : up (y * x⁻¹) ∈ (twistK θ).centralizer (up x) := by
    change (twistK θ).conj _ _ = _
    rw [← conj_ext, show (rationalTwist θ).conj (y * x⁻¹) x = x from hy]
  have h := ((twistK θ).centralizer (up x)).mul_mem hd hbase
  rwa [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] at h

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Target points already in the given coordinate need no further rational
conjugation to keep their representatives in a compact part of the strong locus. -/
theorem compact_fixed_near (hα : FiniteGeometricOuterOrder α) (hG : IsConnectedReductive G)
    (a : rationalPoints HK) {p : rationalPoints G} (m : RegularModel α p) :
    ∃ C : Set (rationalPoints H), IsCompact C ∧ C ⊆ N.strongLocus ∧
      ∀ᶠ q in 𝓝 p, ∀ x, N.Strong x → N.Related x q →
        N.targetCoordinate a x ∈ N.chart.targetT.range → x ∈ C := by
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
  have hw' : IsClosedEmbedding (N.targetCoordinate a) :=
    (Homeomorph.mulRight a⁻¹).isClosedEmbedding.comp
      ((Homeomorph.mulLeft a).isClosedEmbedding.comp hw)
  refine ⟨_, hw'.isCompact_preimage hC, fun x hx => N.strong_of_coordinate a x (hS _ hx), ?_⟩
  filter_upwards [m.toSemisimpleModel.near hG hα hu] with q hq
  obtain ⟨u, h, hz, z, rfl⟩ := hq
  intro x hx hr
  have hr' := hr.source_of_conj (g := z) rfl
  obtain ⟨mq⟩ := NormData.model_of_strong_related hx hr'
  have m' : Nonempty (RegularModel ((BC).mapIso α) (src (u * p))) := by
    rw [rationalExtend_eq_baseChangeBasePoint]
    exact mq.geometric
  intro hi
  have hp : N.targetCoordinate a x ∈ N.chart.pinnedNorm (src (u * p)) := by
    have := NormData.pinned_coordinate N hr' 1 a
    rw [ParabolicChart.conj_one] at this
    exact this hi
  rw [map_mul] at m' hp
  exact hB (src u) ⟨u, ⟨h, hz⟩, rfl⟩ m'.some hp

theorem compact_fixed (hα : FiniteGeometricOuterOrder α) (hG : IsConnectedReductive G)
    (a : rationalPoints HK) {S : Set (rationalPoints G)} (hc : IsCompact S)
    (hs : ∀ p ∈ S, Nonempty (RegularModel α p)) :
    ∃ C : Set (rationalPoints H), IsCompact C ∧ C ⊆ N.strongLocus ∧
      ∀ p ∈ S, ∀ x, N.Related x p → N.targetCoordinate a x ∈ N.chart.targetT.range → x ∈ C := by
  choose C hC hS hB using fun p : S => N.compact_fixed_near hα hG a (hs p.val p.property).some
  obtain ⟨t, ht⟩ := hc.elim_nhds_subcover'
    (fun p h => {q | ∀ x, N.Strong x → N.Related x q →
      N.targetCoordinate a x ∈ N.chart.targetT.range → x ∈ C ⟨p, h⟩}) (fun p h => hB ⟨p, h⟩)
  refine ⟨_, isCompact_iUnion (fun i : t => hC i.val), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hS i.val hi
  · intro p hp x hr ha
    obtain ⟨i, hi, hb⟩ := Set.mem_iUnion₂.mp (ht hp)
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hb x (N.strong_of_related (p := ⟨p, hs p hp⟩) hr) hr ha⟩

/-- All rational target norms of points in a source set. -/
def normRegion (S : Set (rationalPoints G)) : Set (rationalPoints H) :=
  {x | ∃ p ∈ S, N.Related x p}

theorem away_fixed (hα : FiniteGeometricOuterOrder α) (hG : IsConnectedReductive G)
    {S : Set (rationalPoints G)} (hc : IsCompact S)
    (hs : ∀ p ∈ S, Nonempty (RegularModel α p)) {x : rationalPoints H} (hx : ¬ N.Strong x)
    {z : rationalPoints H} (hz : N.Strong z) :
    ∀ᶠ y in 𝓝 x, y * z⁻¹ ∈ (rationalTwist θ).centralizer z → y ∉ N.normRegion S := by
  obtain ⟨a, ha⟩ := N.coordinate_at hz
  obtain ⟨C, hC, hsub, hB⟩ := N.compact_fixed hα hG a hc hs
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds (show x ∈ Cᶜ from fun h => hx (hsub h))]
    with y hy
  rintro he ⟨p, hp, hr⟩
  exact hy (hB p hp y hr (ha y he))

end NormData

namespace TargetLevi
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y V : StableSpace F}
  (W : TargetLevi Y V)

/-- Project an auxiliary Levi point to the ambient base group, even off the
ambient regular locus. -/
def downPoint (x : rationalPoints V.J) : rationalPoints Y.H :=
  Y.E.project (W.W.up.chart.j x)

theorem continuous_downPoint : Continuous W.downPoint :=
  Y.E.continuous_project.comp W.W.up.chart.continuous_j

theorem downPoint_conj (g x : rationalPoints V.J) :
    W.downPoint ((rationalTwist V.φ).conj g x) =
      (rationalTwist Y.θ).conj (Y.E.project (W.W.up.chart.i g)) (W.downPoint x) := by
  rw [downPoint, ← W.W.up.chart.conj_i, Y.E.project_conj]
  rfl

theorem downPoint_slice (x y : rationalPoints V.J)
    (h : y * x⁻¹ ∈ (rationalTwist V.φ).centralizer x) :
    W.downPoint y * (W.downPoint x)⁻¹ ∈ (rationalTwist Y.θ).centralizer (W.downPoint x) := by
  have he : W.W.up.chart.i (y * x⁻¹) * W.W.up.chart.j x = W.W.up.chart.j y := by
    have := W.W.up.chart.left (y * x⁻¹) x
    change W.W.up.chart.j (y * x⁻¹ * x) = W.W.up.chart.i (y * x⁻¹) * W.W.up.chart.j x at this
    rw [inv_mul_cancel_right] at this
    exact this.symm
  have he' : Y.E.project (W.W.up.chart.i (y * x⁻¹)) = W.downPoint y * (W.downPoint x)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, downPoint, downPoint, ← map_mul, he]
  change (rationalTwist Y.θ).conj _ _ = _
  rw [← he', ← W.downPoint_conj, show (rationalTwist V.φ).conj (y * x⁻¹) x = x from h]

variable [CharZero F] (A : LocalMatching X Y)

/-- A nonstrong ambient image has a neighborhood on the regular auxiliary
Levi disjoint from norms of a given compact regular source set. -/
theorem away_normRegion {S : Set (rationalPoints X.G)} (hc : IsCompact S)
    (hs : ∀ p ∈ S, Nonempty (RegularModel X.α p)) (d : Regular V.φ)
    (hd : ¬ A.N.Strong (W.downPoint d.val)) :
    ∀ᶠ b : Regular V.φ in 𝓝 d, W.downPoint b.val ∉ A.N.normRegion S := by
  have hJ := V.E.upstairs.isConnectedReductive
  have : IsAffineHom V.J.X.hom := hJ.isAffineHom
  have hslice : ∀ᶠ q in 𝓝 d.val, ∀ b : Regular V.φ, b.val = q → RegularSlice.Same d b →
      W.downPoint b.val ∉ A.N.normRegion S := by
    by_cases h : ∃ z : Regular V.φ, RegularSlice.Same d z ∧ A.N.Strong (W.downPoint z.val)
    · obtain ⟨z, hz, hr⟩ := h
      have hn := A.N.away_fixed X.D.finiteOrder X.D.reductive hc hs hd hr
      filter_upwards [(W.continuous_downPoint.tendsto d.val).eventually hn] with q hq
      rintro b rfl hb
      apply hq
      apply W.downPoint_slice
      rw [← hz.rational]
      have h' := ((rationalTwist V.φ).centralizer d.val).mul_mem hb
        (((rationalTwist V.φ).centralizer d.val).inv_mem hz)
      rwa [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at h'
    · filter_upwards with q
      rintro b _ hb ⟨p, hp, hr⟩
      exact h ⟨b, hb, A.N.strong_of_related (p := ⟨p, hs p hp⟩) hr⟩
  have hn := RegularSlice.near hJ V.E.innerUp d hslice
  filter_upwards [(continuous_subtype_val.tendsto d).eventually hn] with b hb
  obtain ⟨q, hq, hqd, g, hg⟩ := hb
  have mq : RegularModel V.φ q := by
    have h := b.property.some.transport (V.J.innerIso g⁻¹) (adjointAt_conj _ _ _)
    rw [← hg, ← TwistedSpace.conj_mul, mul_inv_cancel, ParabolicChart.conj_one] at h
    exact h
  intro h
  apply hq ⟨q, ⟨mq⟩⟩ rfl hqd
  obtain ⟨p, hp, t, a, c, ha, hc'⟩ := h
  have he := conj_ext Y.θ (Y.E.project (W.W.up.chart.i g)) (W.downPoint q)
  rw [← W.downPoint_conj, hg, rationalExtend_eq_baseChangeBasePoint,
    rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint] at he
  refine ⟨p, hp, t, a, c * (baseChangeBasePoint (toAlgebraicClosure F) Y.H
    (Y.E.project (W.W.up.chart.i g)))⁻¹, ha, ?_⟩
  rw [TwistedSpace.conj_mul, hc', he, ← TwistedSpace.conj_mul, mul_inv_cancel,
    ParabolicChart.conj_one]

end TargetLevi
end Langlands.Endoscopy.SimultaneousTransfer
