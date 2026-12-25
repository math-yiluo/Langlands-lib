import Langlands.Endoscopy.Cover.Presentation
import Langlands.Endoscopy.Cover.SplitQuotientProof

/-! # Exactness and lifts for the admissible torus presentation -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory Topology

universe u v w r s t

/-- Pulling back a compact-kernel extension gives a topologically exact row. -/
theorem pullback_ses {K : Type u} {A : Type v} {T : Type w} {H : Type s}
    [Group K] [Group A] [Group T] [Group H]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace T] [TopologicalSpace H]
    [CompactSpace K] [T2Space A] [T2Space T] [T2Space H]
    [LocallyCompactSpace A] [LocallyCompactSpace H]
    [IsTopologicalGroup A] [IsTopologicalGroup H]
    (D : GroupExtension K A T) (hD : TopologicalGroup.IsSES D.inl D.rightHom)
    (f : H →* T) (hf : Continuous f) :
    LocallyCompactSpace (Pullback D.rightHom f) ∧
    TopologicalGroup.IsSES (pullbackExtension D f).inl (pullbackExtension D f).rightHom := by
  let B := pullbackExtension D f
  have hclosed : IsClosed (pullbackSubgroup D.rightHom f : Set (A × H)) :=
    isClosed_eq (hD.isOpenQuotientMap.continuous.comp continuous_fst) (hf.comp continuous_snd)
  have hi : Continuous B.inl :=
    (hD.isClosedEmbedding.continuous.prodMk (continuous_const (y := (1 : H)))).subtype_mk _
  have hp : Continuous B.rightHom := continuous_snd.comp continuous_subtype_val
  have hproper : IsProperMap B.rightHom := by
    apply isProperMap_of_comp_of_t2 hp (hf.prodMk continuous_id)
    have hh := ((compactKernel_proper D hD).prodMap (isProperMap_id (X := H))).comp
      hclosed.isClosedEmbedding_subtypeVal.isProperMap
    convert hh using 1
    funext z
    exact Prod.ext z.property.symm rfl
  exact ⟨hclosed.locallyCompactSpace, hi.isClosedEmbedding B.inl_injective,
    MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (hproper.isClosedMap.isQuotientMap hp B.rightHom_surjective),
    MonoidHom.mulExact_iff.mpr B.range_inl_eq_ker_rightHom.symm⟩

/-- The quotient cover and the two lifts, including their common restriction. -/
theorem presentation : PresentationStatement.{u,v,w,r,s,t} := by
  intro K A T U H G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P D σ hσ hR hD hf hj hcont
  let B := pullbackExtension D P.torus
  obtain ⟨hloc,hB⟩ := pullback_ses D hD P.torus hf
  have hc : B.inl.range ≤ Subgroup.center _ :=
    pullbackExtension_central D P.torus (by
      intro a _
      exact Subgroup.mem_center_iff.mpr (fun b => mul_comm b a))
  have hrel : Continuous (P.relation D σ hσ) :=
    (hcont.inv.prodMk hR.isClosedEmbedding.continuous).subtype_mk _
  obtain ⟨ht,ht2,hl,hc',he,-,-⟩ := splitQuotient K _ H U G B P.row hc hB hR
    (P.relation D σ hσ) rfl hrel
  have hq : Continuous (P.quotientMap D σ hσ) := QuotientGroup.continuous_mk
  let l := pullbackLift D.rightHom P.torus (MonoidHom.id A) (P.sectionHom.comp D.rightHom)
    (MonoidHom.ext fun a => (DFunLike.congr_fun P.rightInverse (D.rightHom a)).symm)
  have hlift : Continuous l :=
    (continuous_id.prodMk (hj.comp hD.isOpenQuotientMap.continuous)).subtype_mk _
  have hker : Continuous (pullbackKerLift D.rightHom P.torus) :=
    ((continuous_const (y := (1 : A))).prodMk continuous_subtype_val).subtype_mk _
  refine ⟨ht, ht2, hl, hc', he, hq.comp hker, rfl, hq.comp hlift, rfl, ?_, ?_⟩
  · apply MonoidHom.ext
    intro k
    apply congrArg (P.quotientMap D σ hσ)
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change P.sectionHom (D.rightHom (D.inl k)) = 1
    rw [D.rightHom_inl, map_one]
  intro u
  have hr : P.quotientMap D σ hσ (P.relation D σ hσ u) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
  have hu : pullbackKerLift D.rightHom P.torus (P.scTorus u) =
      P.relation D σ hσ u * l (σ u) := by
    apply Subtype.ext
    refine Prod.ext (inv_mul_cancel (σ u)).symm ?_
    change P.row.inl u * P.sectionHom (P.torusMap u) =
      P.row.inl u * P.sectionHom (D.rightHom (σ u))
    rw [show D.rightHom (σ u) = P.torusMap u from DFunLike.congr_fun hσ u]
  change P.quotientMap D σ hσ (pullbackKerLift D.rightHom P.torus (P.scTorus u)) =
    P.quotientMap D σ hσ (l (σ u))
  rw [hu, map_mul, hr, one_mul]

end Langlands.Endoscopy.Cover
