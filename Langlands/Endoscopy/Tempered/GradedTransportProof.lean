import Langlands.Endoscopy.Tempered.GradedTransportStatement
import Langlands.Endoscopy.Tempered.GradedCompactProof

/-! # Filtration quotients under open group embeddings -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix QuotientIntegration

/-- An open subgroup acts on the ambient coset space with clopen orbits. -/
theorem compactLeftQuotientComap {G H : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Topology.IsOpenEmbedding f) (Q : Subgroup H)
    (hc : CompactSpace (LeftQuotient Q)) : CompactSpace (LeftQuotient (Q.comap f)) := by
  rw [Induction.compactSpace_leftQuotient_iff] at hc ⊢
  let P := Q.comap f
  have rel (a b : G) : (QuotientGroup.mk a : G ⧸ P) = QuotientGroup.mk b ↔
      (QuotientGroup.mk (f a) : H ⧸ Q) = QuotientGroup.mk (f b) := by
    rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_comap, map_mul, map_inv]
  let φ : G ⧸ P → H ⧸ Q := Quotient.map f fun a b h => Quotient.exact ((rel a b).mp (Quotient.sound h))
  have hi : Function.Injective φ := by
    intro a b
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact (rel a b).mpr
  have he : Topology.IsOpenEmbedding φ := by
    rw [Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap]
    refine ⟨QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp ?_, hi,
      QuotientGroup.isOpenQuotientMap_mk.isOpenMap_iff.mpr ?_⟩
    · exact QuotientGroup.continuous_mk.comp hf.continuous
    · exact QuotientGroup.isOpenMap_coe.comp hf.isOpenMap
  have hr : IsClosed (Set.range φ) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    let u (g : G) := (QuotientGroup.mk (f g * a) : H ⧸ Q)
    have hu : IsOpenMap u := QuotientGroup.isOpenMap_coe.comp
      ((isOpenMap_mul_right a).comp hf.isOpenMap)
    refine ⟨Set.range u, ?_, hu.isOpen_range, 1, by simp [u]⟩
    rintro _ ⟨g, rfl⟩ ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    change (QuotientGroup.mk (f b) : H ⧸ Q) = QuotientGroup.mk (f g * a) at hy
    apply hx
    refine ⟨QuotientGroup.mk (g⁻¹ * b), ?_⟩
    change (QuotientGroup.mk (f (g⁻¹ * b)) : H ⧸ Q) = QuotientGroup.mk a
    rw [QuotientGroup.eq] at hy ⊢
    rwa [map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc]
  exact ⟨he.isEmbedding.isCompact_iff.mpr (by rw [Set.image_univ]; exact hr.isCompact)⟩

/-- Pull back the filtration subgroup, transporting its defining inclusions. -/
theorem gradedTransport : GradedTransportStatement := by
  intro G H _ _ _ _ _ _ F ι _ _ _ N r τ ε ρ C f T hf he K hK hk hb hm W ht hi ho
  let U := fun i => (W i).map T.toLinearMap
  have hut : (⨆ i, U i) = ⊤ := by
    unfold U
    rw [← Submodule.map_iSup, ht, Submodule.map_top, LinearMap.range_eq_top]
    exact T.surjective
  have hui : iSupIndep U := LinearMap.iSupIndep_map T.toLinearMap T.injective hi
  have huo : ∀ i j, i + j ≠ 0 → ∀ x ∈ U i, ∀ y ∈ U j, C.B x y = 0 := by
    rintro i j hij _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ho i j hij x hx y hy
  obtain ⟨Q, hQ, hc⟩ := gradedCompact C K hK hk hb hm U hut hui huo
  refine ⟨Q.comap f, ?_, compactLeftQuotientComap f hf Q hc⟩
  have hmem (a : ℤ) (v : ι → F) : T v ∈ gradeAtLeast U a ↔ v ∈ gradeAtLeast W a := by
    have eq : gradeAtLeast U a = (gradeAtLeast W a).map T.toLinearMap := by
      unfold gradeAtLeast U
      rw [Submodule.map_iSup]
    rw [eq]
    exact ⟨fun ⟨w, hw, h⟩ => T.injective h ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  intro g
  rw [Subgroup.mem_comap, hQ]
  constructor
  · intro h a v hv
    apply (hmem _ _).mp
    rw [he]
    exact h a _ ((hmem a v).mpr hv)
  · intro h a v hv
    obtain ⟨w, rfl⟩ := T.surjective v
    rw [← he]
    exact (hmem _ _).mpr (h a w ((hmem a w).mp hv))

end Langlands.Endoscopy.Tempered
