import Langlands.Representation.CuspidalInduction.CoverCenter
import Langlands.Representation.Smooth.Admissibility.ZCompactProof

/-! The center upstairs satisfies the actual Henniart–Vignéras hypothesis.
The image of the center in the discrete quotient need only be a subgroup. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands.ZCompact
variable {G E : Type*} [Group G] [Group E] [TopologicalSpace G] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] {q : E →* G}

private abbrev commCenter (M : Type*) [Group M] : CommGroup (Subgroup.center M) :=
  { (inferInstance : Group (Subgroup.center M)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a) }

theorem center_closed : IsClosed (Subgroup.center E : Set E) := by
  have e : (Subgroup.center E : Set E) = ⋂ g : E, {z | g*z = z*g} := by
    ext z
    simp only [SetLike.mem_coe,Subgroup.mem_center_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  rw [e]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)

theorem almostFG_center (ext : Extension q) (h : AlmostFG (Subgroup.center G)) :
    AlmostFG (Subgroup.center E) := by
  let _ := commCenter G
  let _ := commCenter E
  obtain ⟨K,hK,hn,hfg⟩ := h
  let f : Subgroup.center E →* Subgroup.center G :=
    (q.comp (Subgroup.center E).subtype).codRestrict _ fun z => project_center ext.onto z.property
  let v := (QuotientGroup.mk' K.toSubgroup).comp f
  have e : (v.ker : Set (Subgroup.center E)) = f ⁻¹' (K : Set (Subgroup.center G)) := by
    ext z
    exact QuotientGroup.eq_one_iff (f z)
  have cf : Continuous f := (ext.cont.comp continuous_subtype_val).subtype_mk _
  have ho : IsOpen (v.ker : Set (Subgroup.center E)) := e.symm ▸ K.isOpen.preimage cf
  refine ⟨⟨v.ker,ho⟩,?_,show v.ker.Normal from inferInstance,?_⟩
  · change IsCompact (v.ker : Set (Subgroup.center E))
    rw [e]
    have he : f ⁻¹' (K : Set (Subgroup.center G)) =
        (Subtype.val : Subgroup.center E → E) ⁻¹' (q ⁻¹' (Subtype.val '' (K : Set (Subgroup.center G)))) := by
      ext z
      exact ⟨fun hz => ⟨f z,hz,rfl⟩,fun ⟨t,ht,eq⟩ => by
        change f z ∈ K
        rwa [← (show t = f z from Subtype.ext eq)]⟩
    rw [he]
    exact center_closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
      ((proper ext).isCompact_preimage (hK.image continuous_subtype_val))
  · change Group.FG (Subgroup.center E ⧸ v.ker)
    have : Module.Finite ℤ (Additive (Subgroup.center G ⧸ K.toSubgroup)) :=
      Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp hfg)
    exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp
      (Module.Finite.of_injective (MonoidHom.toAdditive (QuotientGroup.kerLift v)).toIntLinearMap
        (QuotientGroup.kerLift_injective v)))

end CuspidalInduction.Cover
