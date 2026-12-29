import Langlands.Endoscopy.Weighted.RationalOrbitLevels

/-! # A common compact subgroup for rational orbit cells -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup.RationalChart
open MulAction _root_.Topology
universe u v w r s t l
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {G : Type u} [Group G] {S : LangSubgroup G} {J : Type u} [CommGroup J]
  {F : Type v} [Field F] {D : LieSumData.{v,w,r,s,t,l} F} {K : Subgroup D.G}
  {X : Type*} [MulAction G X] (P : S.RationalChart J D K X)

/-- Centralizer elements fixed after embedding in the geometric group. -/
def rationalCenter : Subgroup J := (S.frob.comp P.embed).eqLocus P.embed

private theorem commute_twist (a : J) (c : D.C) :
    (P.transporter c)⁻¹ * P.embed a * P.transporter c =
      (S.frob (P.transporter c))⁻¹ * P.embed a * S.frob (P.transporter c) := by
  obtain ⟨b, ht⟩ := P.exists_twist c
  rw [S.defect_mk, eq_div_iff_mul_eq'] at ht
  conv_lhs => rw [← ht, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (P.embed a),
    ← map_mul, mul_comm a, map_mul]
  simp only [← mul_assoc, inv_mul_cancel_right]

private theorem fixed_conjugation_iff (a : J) (c : D.C) :
    a ∈ P.rationalCenter ↔
    S.frob ((P.transporter c)⁻¹ * P.embed a * P.transporter c) =
      (P.transporter c)⁻¹ * P.embed a * P.transporter c := by
  change S.frob (P.embed a) = P.embed a ↔ _
  rw [map_mul, map_mul, map_inv]
  conv_rhs => rhs; rw [P.commute_twist]
  rw [mul_left_inj, mul_right_inj]

theorem conjugate_mem (c : D.C) (z : stabilizer D.G (D.point c)) :
    P.conjugate c z ∈ P.rationalCenter := by
  rw [P.fixed_conjugation_iff _ c, mul_assoc, P.conjugate_mul, inv_mul_cancel_left, P.fixed_group]

theorem conjugate_range (hr : ∀ g, S.frob g = g → g ∈ P.extend.range) (c : D.C) :
    (P.conjugate c).range = P.rationalCenter := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact P.conjugate_mem c z
  intro a ha
  obtain ⟨g, hg⟩ := hr _ ((P.fixed_conjugation_iff a c).mp ha)
  have hz : g ∈ stabilizer D.G (D.point c) := by
    apply mem_stabilizer_iff.mpr
    apply P.injective
    rw [← P.action, ← P.transport, hg, mul_smul, smul_inv_smul, mul_smul,
      (P.centralizer _).mpr ⟨a, rfl⟩]
  refine ⟨⟨g, hz⟩, P.inj ?_⟩
  apply mul_right_cancel (b := P.transporter c)
  rw [P.conjugate_mul, hg, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (he : IsEmbedding P.extend) (hr : ∀ g, S.frob g = g → g ∈ P.extend.range)

include he in
theorem conjugate_embedding (c : D.C) : IsEmbedding (P.embed.comp (P.conjugate c)) := by
  have e : ⇑(P.embed.comp (P.conjugate c)) = (Homeomorph.mulRight (P.transporter c)⁻¹) ∘
      (Homeomorph.mulLeft (P.transporter c)) ∘ P.extend ∘ Subtype.val := by
    funext z
    change P.embed (P.conjugate c z) = P.transporter c * P.extend z.val * (P.transporter c)⁻¹
    rw [← P.conjugate_mul, mul_inv_cancel_right]
  rw [e]
  exact (Homeomorph.mulRight _).isEmbedding.comp ((Homeomorph.mulLeft _).isEmbedding.comp
    (he.comp IsEmbedding.subtypeVal))

variable {c d : D.C} (U : D.UnitCosets c) (V : D.UnitCosets d)

/-- Transport of the maximal compact in the centralizer of a rational point. -/
def transportedCompact : Subgroup J := U.T.map (P.conjugate c)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem transportedCompact_le : P.transportedCompact U ≤ P.rationalCenter := by
  rintro _ ⟨z, _, rfl⟩
  exact P.conjugate_mem c z

include he hr in
theorem compact_le (L : Subgroup J) (hl : L ≤ P.rationalCenter)
    (hc : IsCompact (P.embed '' (L : Set J))) : L ≤ P.transportedCompact U := by
  rw [← P.conjugate_range hr c] at hl
  have h := Subgroup.map_comap_eq_self hl
  have h' : IsCompact ((L.comap (P.conjugate c)) : Set (stabilizer D.G (D.point c))) := by
    rw [(P.conjugate_embedding he c).isCompact_iff]
    change IsCompact ((P.embed ∘ (P.conjugate c)) '' (L.comap (P.conjugate c) : Set _))
    rw [Set.image_comp]
    change IsCompact (P.embed '' ((L.comap (P.conjugate c)).map (P.conjugate c) : Set J))
    rwa [h]
  exact h.ge.trans (Subgroup.map_mono (U.maximal _ h'))

include he hr in
theorem transportedCompact_eq : P.transportedCompact U = P.transportedCompact V := by
  have h (b : D.C) (W : D.UnitCosets b) :
      IsCompact (P.embed '' (P.transportedCompact W : Set J)) := by
    change IsCompact (P.embed '' (P.conjugate b '' (W.T : Set _)))
    rw [← Set.image_comp]
    exact W.compactT.image (P.conjugate_embedding he b).continuous
  exact le_antisymm (P.compact_le he hr V _ (P.transportedCompact_le U) (h c U))
    (P.compact_le he hr U _ (P.transportedCompact_le V) (h d V))

end Langlands.Endoscopy.Weighted.LangSubgroup.RationalChart
