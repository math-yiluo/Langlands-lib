import Langlands.AlgebraicGeometry.Picard.CurvePicardSmoothAtlasStatement
import Langlands.AlgebraicGeometry.Picard.CurvePicardSmoothPresentation
import Langlands.AlgebraicGeometry.Picard.SmoothAutomorphismEtaleAtlasProof
import Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityProof

/-! # Smoothness of the relative Picard sheaf of a proper family of curves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Picard

open AlgebraicSpace AlgebraicSpace.SmoothRelationQuotient PicardGroupoid

private theorem smooth_of_etale_atlas_of_smooth_cover {S : Scheme.{u}} {F : Presheaf S}
    {U V : Over S} {q : (schemeYoneda S).obj U ⟶ F} {a : (schemeYoneda S).obj V ⟶ F}
    (hq : AlgebraicSpace.IsSmooth q) (hs : IsSurjective q) (ha : IsEtale a) [Smooth U.hom] :
    Smooth V.hom := by
  let P := hq.representable.pullback a
  let p : P ⟶ V := hq.representable.snd a
  obtain ⟨b, hb⟩ := (schemeYoneda S).map_surjective (hq.representable.fst a)
  have sq : IsPullback ((schemeYoneda S).map b) ((schemeYoneda S).map p) q a := by
    rw [hb]
    exact hq.representable.isPullback a
  have : Smooth p.left := hq.projection a _ p sq
  have : Surjective p.left := hs.projection a _ p sq
  have : Etale b.left := ha.projection q _ b sq.flip
  have : Smooth (p.left ≫ V.hom) := by
    rw [Over.w p, ← Over.w b]
    infer_instance
  exact Langlands.AlgebraicGeometry.smooth_of_smooth_of_surjective_of_smooth_comp p.left V.hom

private theorem smoothEtalePicardAtlas_of_smoothPresentation {S X : Scheme.{u}} (f : X ⟶ S)
    {U : Over S} (L : LineBundle ((relativeSpace f).obj U))
    (hL : IsSmoothSurjectivePresentation f L) [Smooth U.hom]
    (hAut : HasSmoothRelativeAutomorphismSchemes f) :
    Presheaf.IsSheaf (AlgebraicSpace.fppfTopology S)
      (RelativePicard.etaleClassSheafPresheaf f) ∧
    ∃ (V : Over S) (a : (schemeYoneda S).obj V ⟶ RelativePicard.etaleClassSheafPresheaf f),
      IsEtale a ∧ IsSurjective a ∧ Smooth V.hom := by
  have hU : LocallyOfFiniteType U.hom := inferInstance
  obtain ⟨A, R, a, b, r, s, eA, _eR, ha, hb, hsa, _hsurja, hsb, _hsurjb,
    _hr, _hs, _hsr, _hss, hPB, hA, hEquiv, hSmooth⟩ :=
    exists_smoothArrowRelation f L hL hU hAut
  obtain ⟨hF, hD, _, hq, hqSurj, W, c, hc, hcSurj, _⟩ :=
    smoothRelationQuotient S A ((schemeToSpace S).obj R)
      ((schemeYoneda S).map r) ((schemeYoneda S).map s) hEquiv hSmooth hA
  have hAtlas : ∃ (W : Over S)
      (c : (schemeYoneda S).obj W ⟶ (arrowKernelQuotientSheaf f L r s eA hPB).obj),
      IsEtale c ∧ IsSurjective c :=
    ⟨W, c, hc, hcSurj⟩
  let B := arrowKernelQuotientSpace f L r s eA hPB hF hD hAtlas
  have hqa := (arrowKernelQuotientMap_fst f L r s eA hPB).trans ha
  have hqb := (arrowKernelQuotientMap_snd f L r s eA hPB).trans hb
  have hSmoothB : HasSmoothProjections B
      (arrowKernelQuotientFst f L r s eA hPB)
      (arrowKernelQuotientSnd f L r s eA hPB) :=
    (smoothProjectionAtlasOfSmoothCover
      (fun _ _ _ p g hp hs hpg ↦
        @Langlands.AlgebraicGeometry.smooth_of_smooth_of_surjective_of_smooth_comp
          _ _ _ p g hp hs hpg)
      B (arrowKernelQuotientFst f L r s eA hPB) (arrowKernelQuotientSnd f L r s eA hPB)
      (arrowKernelQuotientMap f L r s eA hPB) hq hqSurj a b hqa hqb hsa hsb).hasSmoothProjections
  obtain ⟨hF₂, _, _, hq₂, hqSurj₂, V, d, hd, hdSurj, _⟩ :=
    smoothRelationQuotient S U B (arrowKernelQuotientFst f L r s eA hPB)
      (arrowKernelQuotientSnd f L r s eA hPB)
      (arrowKernelQuotientSpace_isEquivalenceRelation f L r s eA hPB hF hD hAtlas)
      hSmoothB hU
  let e := arrowClassQuotientPicardIso f L r s eA hPB hF hD hAtlas
    (etaleFamilyMap_isLocallySurjective f L hL)
  exact ⟨(Presheaf.isSheaf_of_iso_iff e).mp hF₂, V, d ≫ e.hom, hd.comp_iso e,
    hdSurj.comp_iso e, smooth_of_etale_atlas_of_smooth_cover hq₂ hqSurj₂ hd⟩

/-- The Picard sheaf of a proper family of curves has a smooth étale atlas
when the stack presentation and the relative automorphism schemes are supplied. -/
theorem curvePicardSmoothAtlas : CurvePicardSmoothAtlasStatement.{u} := by
  intro S X f hS hf hDim hStack hAut
  let := hS
  let := hf
  obtain ⟨U, L, hU, hL⟩ := hStack
  let := hU
  let := smooth_of_curvePicardPresentation f hDim L hL
  obtain ⟨hF, V, a, ha, hs, hV⟩ := smoothEtalePicardAtlas_of_smoothPresentation f L hL hAut
  let e := RelativePicard.etaleFppfClassPresheafIso f hF ≪≫
    (picardFunctorIsoClassSheafPresheaf f).symm
  exact ⟨V, a ≫ e.hom, ha.comp_iso e, hs.comp_iso e, hV⟩

end Langlands.AlgebraicGeometry.Picard
