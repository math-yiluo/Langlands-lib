import Langlands.Geometry.Analytic.GroundFieldExtensionSaturatedCone
import Langlands.Geometry.Analytic.ReindexedSaturationComparison

/-! # Scalar extension of the actual small analytic fibre product -/

noncomputable section

universe u u' v w

namespace Langlands.Analytic.AffinoidAtlasPresentation.GroundFieldExtension

open CategoryTheory Limits SaturatedAtlasPresentation
open IndexedAffinoidAtlas.GroundFieldExtension (presentation)

section ReindexComparison

variable {L : Type u'} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
  {A B : AffinoidAtlasPresentation.{u', v, w} L} {I J : Type v}

private def reindexComparisonIso (A : AffinoidAtlasPresentation.{u', v, w} L) {I : Type v}
    (e : I ≃ A.atlas.Index) :
    localizationFunctor.obj (ofSaturation A) ≅ localizationFunctor.obj (ofSaturation (A.reindex e)) :=
  let c := A.compatibleFromSaturationReindex e
  (localizationFunctor (K := L)).mapIso (ofSaturation A).saturationIso.symm ≪≫
    localizedQuasiIso c.saturationExtension
      (c.isQuasiIso_saturationExtension_iff.mpr (A.isQuasiIso_fromSaturationReindex e))

private theorem reindexComparisonIso_naturality (eA : I ≃ A.atlas.Index) (eB : J ≃ B.atlas.Index)
    (f : CompatibleStrongHom A B) :
    localizationFunctor.map (show ofSaturation A ⟶ ofSaturation B from f.saturationExtension) ≫
        (reindexComparisonIso B eB).hom =
      (reindexComparisonIso A eA).hom ≫
        localizationFunctor.map (show ofSaturation (A.reindex eA) ⟶ ofSaturation (B.reindex eB) from
          (f.reindex eA eB).saturationExtension) := by
  let F : ofSaturation A ⟶ ofSaturation B := f.saturationExtension
  let F' : ofSaturation (A.reindex eA) ⟶ ofSaturation (B.reindex eB) := (f.reindex eA eB).saturationExtension
  let G := geometricCompatibleMap F
  let G' : ofSaturation A.saturatedPresentation ⟶ ofSaturation B.saturatedPresentation :=
    G.saturationExtension
  let a : ofSaturation A.saturatedPresentation ⟶ ofSaturation (A.reindex eA) :=
    (A.compatibleFromSaturationReindex eA).saturationExtension
  let b : ofSaturation B.saturatedPresentation ⟶ ofSaturation (B.reindex eB) :=
    (B.compatibleFromSaturationReindex eB).saturationExtension
  let s : ofSaturation A ⟶ ofSaturation A.saturatedPresentation := (ofSaturation A).saturationIso.inv
  let t : ofSaturation B ⟶ ofSaturation B.saturatedPresentation := (ofSaturation B).saturationIso.inv
  have hg : G' ≫ b = a ≫ F' :=
    (CompatibleStrongHom.saturationExtension_comp G (B.compatibleFromSaturationReindex eB)).symm.trans
      ((congrArg CompatibleStrongHom.saturationExtension
        (compatibleFromSaturationReindex_natural eA eB f)).trans
          (CompatibleStrongHom.saturationExtension_comp
            (A.compatibleFromSaturationReindex eA) (f.reindex eA eB)))
  have hs : F ≫ t = s ≫ G' := (saturationComparisonNatIso (K := L)).inv.naturality F
  have he : (F ≫ t) ≫ b = (s ≫ a) ≫ F' :=
    (congrArg (fun m => m ≫ b) hs).trans
      ((Category.assoc s G' b).trans ((congrArg (fun m => s ≫ m) hg).trans
        (Category.assoc s a F').symm))
  let Q := localizationFunctor (K := L)
  change Q.map F ≫ (Q.map t ≫ Q.map b) = (Q.map s ≫ Q.map a) ≫ Q.map F'
  calc
    Q.map F ≫ (Q.map t ≫ Q.map b) = (Q.map F ≫ Q.map t) ≫ Q.map b := (Category.assoc _ _ _).symm
    _ = Q.map ((F ≫ t) ≫ b) :=
      (congrArg (fun m => m ≫ Q.map b) (Q.map_comp F t).symm).trans (Q.map_comp _ _).symm
    _ = Q.map ((s ≫ a) ≫ F') := congrArg Q.map he
    _ = (Q.map s ≫ Q.map a) ≫ Q.map F' :=
      (Q.map_comp (s ≫ a) F').trans (congrArg (fun m => m ≫ Q.map F') (Q.map_comp s a))

end ReindexComparison

variable (K : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]

private abbrev onCompatible : CompatibleAtlasPresentation.{u, v, w} K ⥤
    LocalizedCategory.{u', max u' w, max u' w} (K := L) :=
  compatibleFunctor K L ⋙ CompatibleAtlasPresentation.saturationFunctor ⋙ localizationFunctor

private def retainedComparisonIso (A : AffinoidAtlasPresentation.{u, v, w} K) :
    (onCompatible K L).obj ⟨A⟩ ≅ localizationFunctor.obj (ofSaturation (retainedPresentation K L A)) :=
  reindexComparisonIso (presentation K L A.atlas)
    (Equiv.ulift : ULift.{max u' w} A.atlas.Index ≃ A.atlas.Index)

private abbrev localizedRetainedMap {A B : AffinoidAtlasPresentation.{u, v, w} K}
    (f : CompatibleStrongHom A B) :
    localizationFunctor.obj (ofSaturation (retainedPresentation K L A)) ⟶
      localizationFunctor.obj (ofSaturation (retainedPresentation K L B)) :=
  localizationFunctor.map (show ofSaturation (retainedPresentation K L A) ⟶
    ofSaturation (retainedPresentation K L B) from (retainedMap K L f).saturationExtension)

private theorem retainedComparisonIso_naturality {A B : AffinoidAtlasPresentation.{u, v, w} K}
    (f : CompatibleStrongHom A B) :
    (onCompatible K L).map (show (⟨A⟩ : CompatibleAtlasPresentation K) ⟶ ⟨B⟩ from f) ≫
        (retainedComparisonIso K L B).hom =
      (retainedComparisonIso K L A).hom ≫ localizedRetainedMap K L f :=
  reindexComparisonIso_naturality Equiv.ulift Equiv.ulift (compatibleMap K L f)

section SmallFibreProduct

open FibreProduct

variable {A B C : AffinoidAtlasPresentation.{u, v, v} K}
  (f : CompatibleStrongHom A C) (g : CompatibleStrongHom B C)
  [Small.{v} (FibreProduct.chartSystem f g).Space]
  (hA : A.atlas.HasAllLocalDomains) (hB : B.atlas.HasAllLocalDomains)
  (hC : C.atlas.HasAllLocalDomains)

private abbrev extendedCompatibleMap
    {U V : AffinoidAtlasPresentation.{u, v, v} K} (e : CompatibleStrongHom U V) :
    (onCompatible K L).obj ⟨U⟩ ⟶ (onCompatible K L).obj ⟨V⟩ :=
  (onCompatible K L).map (show (⟨U⟩ : CompatibleAtlasPresentation K) ⟶ ⟨V⟩ from e)

private theorem extendedCompatibleSmall_isPullback :
    IsPullback (extendedCompatibleMap K L (smallFstHom f g hA hB hC))
      (extendedCompatibleMap K L (smallSndHom f g hA hB hC))
      (extendedCompatibleMap K L f) (extendedCompatibleMap K L g) := by
  apply (FibreProduct.GroundFieldExtension.localizedRetainedSmall_isPullback f g hA hB hC L).of_iso'
    (retainedComparisonIso K L (smallPresentation f g hA hB hC))
    (retainedComparisonIso K L A) (retainedComparisonIso K L B) (retainedComparisonIso K L C)
  · exact (retainedComparisonIso_naturality K L (smallFstHom f g hA hB hC)).symm
  · exact (retainedComparisonIso_naturality K L (smallSndHom f g hA hB hC)).symm
  · exact (retainedComparisonIso_naturality K L f).symm
  · exact (retainedComparisonIso_naturality K L g).symm

end SmallFibreProduct

private abbrev reverseSaturation (A : AffinoidAtlasPresentation.{u, v, v} K) :
    CompatibleStrongHom A.saturatedPresentation A :=
  A.compatibleFromSaturationReindex (Equiv.refl A.atlas.Index)

private theorem reverseSaturation_comp {A : AffinoidAtlasPresentation.{u, v, v} K}
    {B : SaturatedAtlasPresentation.{u, v, v} K} (f : CompatibleStrongHom A B.presentation) :
    (reverseSaturation K A).comp f =
      geometricCompatibleMap
        ((show ofSaturation A ⟶ ofSaturation B.presentation from f.saturationExtension) ≫ B.saturationIso.hom) := by
  let F : ofSaturation A ⟶ ofSaturation B.presentation := f.saturationExtension
  have h := compatibleFromSaturationReindex_natural
    (Equiv.refl A.atlas.Index) (Equiv.refl B.presentation.atlas.Index) f
  change (geometricCompatibleMap F).comp (geometricCompatibleMap B.saturationIso.hom) =
      (reverseSaturation K A).comp f at h
  exact h.symm.trans ((SaturatedAtlasPresentation.compatibleFunctor (K := K)).map_comp _ _).symm

private def extendedReverseSaturationIso (A : AffinoidAtlasPresentation.{u, v, v} K) :
    (localizedFunctor K L).obj (localizationFunctor.obj (ofSaturation A)) ≅
      (onCompatible K L).obj ⟨A⟩ := by
  let c := compatibleMap K L (reverseSaturation K A)
  have h : c.toStrongHom.IsQuasiIso :=
    groundFieldExtensionQuasiIso K L (reverseSaturation K A)
      (A.isQuasiIso_fromSaturationReindex (Equiv.refl A.atlas.Index))
  exact localizedQuasiIso c.saturationExtension (c.isQuasiIso_saturationExtension_iff.mpr h)

private theorem extendedReverseSaturationIso_comp
    {A : AffinoidAtlasPresentation.{u, v, v} K} {B : SaturatedAtlasPresentation.{u, v, v} K}
    (f : CompatibleStrongHom A B.presentation) :
    (extendedReverseSaturationIso K L A).hom ≫ extendedCompatibleMap K L f =
      (localizedFunctor K L).map (localizationFunctor.map
        ((show ofSaturation A ⟶ ofSaturation B.presentation from f.saturationExtension) ≫ B.saturationIso.hom)) := by
  let E := onCompatible.{u, u', v, v} K L
  let c : (⟨A.saturatedPresentation⟩ : CompatibleAtlasPresentation K) ⟶ ⟨A⟩ := reverseSaturation K A
  let f' : (⟨A⟩ : CompatibleAtlasPresentation K) ⟶ ⟨B.presentation⟩ := f
  let F : ofSaturation A ⟶ B :=
    (show ofSaturation A ⟶ ofSaturation B.presentation from f.saturationExtension) ≫ B.saturationIso.hom
  have he : c ≫ f' = geometricCompatibleMap F := reverseSaturation_comp K f
  change E.map c ≫ E.map f' = (localizedFunctor K L).map (localizationFunctor.map F)
  exact (E.map_comp c f').symm.trans
    ((congrArg E.map he).trans (localizedFunctor_map K L F).symm)

/-- The actual localized scalar extension preserves the constructed small
fibre product of the two original saturated strong maps. -/
theorem localizedFunctor_smallFibreProduct_isPullback
    {X Y S : SaturatedAtlasPresentation.{u, v, v} K} (f : X ⟶ S) (g : Y ⟶ S)
    [Small.{v} (FibreProduct.chartSystem (geometricCompatibleMap f) (geometricCompatibleMap g)).Space] :
    IsPullback ((localizedFunctor K L).map (localizationFunctor.map (smallFibreProductFst f g)))
      ((localizedFunctor K L).map (localizationFunctor.map (smallFibreProductSnd f g)))
      ((localizedFunctor K L).map (localizationFunctor.map f))
      ((localizedFunctor K L).map (localizationFunctor.map g)) := by
  let F := geometricCompatibleMap f
  let G := geometricCompatibleMap g
  let P := FibreProduct.smallPresentation F G X.hasAllLocalDomains Y.hasAllLocalDomains S.hasAllLocalDomains
  let p := FibreProduct.smallFstHom F G X.hasAllLocalDomains Y.hasAllLocalDomains S.hasAllLocalDomains
  let q := FibreProduct.smallSndHom F G X.hasAllLocalDomains Y.hasAllLocalDomains S.hasAllLocalDomains
  rw [localizedFunctor_map (K := K) (L := L) f, localizedFunctor_map (K := K) (L := L) g]
  apply (extendedCompatibleSmall_isPullback K L F G X.hasAllLocalDomains Y.hasAllLocalDomains S.hasAllLocalDomains).of_iso'
    (extendedReverseSaturationIso K L P) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · exact (extendedReverseSaturationIso_comp K L p).trans (Category.comp_id _).symm
  · exact (extendedReverseSaturationIso_comp K L q).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

end Langlands.Analytic.AffinoidAtlasPresentation.GroundFieldExtension
