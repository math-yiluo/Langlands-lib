import Langlands.Representation.CuspidalInduction.CoverCenter
import Langlands.Representation.CuspidalInduction.CompactModulo

noncomputable section
namespace CuspidalInduction.Cover
open scoped Pointwise
variable {G E : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G} (ext : Extension q)

include ext in
theorem separable [TopologicalSpace.SeparableSpace G] : TopologicalSpace.SeparableSpace E := by
  obtain ⟨S,hS,hd⟩ := TopologicalSpace.exists_countable_dense G
  have c : (q ⁻¹' S : Set E).Countable := by
    apply (hS.biUnion (fun g _ => (finite_fiber ext g).countable)).mono
    intro a ha
    exact Set.mem_iUnion₂.mpr ⟨q a,ha,rfl⟩
  refine ⟨q ⁻¹' S,c,?_⟩
  apply dense_iff_inter_open.mpr
  intro U ho hu
  obtain ⟨_,⟨e,he,rfl⟩,hs⟩ := dense_iff_inter_open.mp hd _ (ext.opened U ho) (hu.image q)
  exact ⟨e,he,hs⟩

theorem CompactModulo.finite_index [IsTopologicalGroup E] {H J : Subgroup E}
    (b : CompactModulo (Subgroup.center E) (H : Set E)) (op : IsOpen (H : Set E))
    (oj : IsOpen (J : Set E)) (le : J ≤ H) (cen : Subgroup.center E ≤ H) :
    ((J ⊔ Subgroup.center E).comap H.subtype).FiniteIndex := by
  let K := J ⊔ Subgroup.center E
  have ok : IsOpen (K : Set E) := Subgroup.isOpen_mono le_sup_left oj
  have bd : CompactModulo K (H : Set E) := by
    obtain ⟨C,cp,h⟩ := b
    refine ⟨C,cp,fun g hg => ?_⟩
    obtain ⟨a,ha,z,hz,e⟩ := h hg
    exact ⟨a,ha,z,show z ∈ K from (show Subgroup.center E ≤ K from le_sup_right) hz,e⟩
  have co : CompactSpace (H ⧸ K.subgroupOf H) :=
    bd.quotient (sup_le le cen) (H.isClosed_of_isOpen op)
  have ds : DiscreteTopology (H ⧸ K.subgroupOf H) :=
    QuotientGroup.discreteTopology (ok.preimage continuous_subtype_val)
  have : Finite (H ⧸ K.subgroupOf H) := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  change (K.subgroupOf H).FiniteIndex
  exact Subgroup.finiteIndex_of_finite_quotient

end CuspidalInduction.Cover
