import Langlands.Geometry.Analytic.GroundFieldExtensionPullbacks
import Langlands.Geometry.Analytic.LocalizedQuasiEtalePullbackExistence

/-! # Scalar extension of arbitrary localized pullbacks along quasi-étale maps -/

noncomputable section

universe u u' v c c' d d'

namespace Langlands.Analytic.AffinoidAtlasPresentation.GroundFieldExtension

open CategoryTheory Limits SaturatedAtlasPresentation Filter Topology

private theorem map_isPullback_of_iso
    {C : Type c} [Category.{c'} C] {D : Type d} [Category.{d'} D] (E : C ⥤ D)
    {P X Y Z P' X' Y' Z' : C} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {p' : P' ⟶ X'} {q' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (hE : IsPullback (E.map p) (E.map q) (E.map f) (E.map g))
    (eP : P ≅ P') (eX : X ≅ X') (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (hp : p ≫ eX.hom = eP.hom ≫ p') (hq : q ≫ eY.hom = eP.hom ≫ q')
    (hf : f ≫ eZ.hom = eX.hom ≫ f') (hg : g ≫ eZ.hom = eY.hom ≫ g') :
    IsPullback (E.map p') (E.map q') (E.map f') (E.map g') := by
  apply hE.of_iso (E.mapIso eP) (E.mapIso eX) (E.mapIso eY) (E.mapIso eZ)
  · simpa only [Functor.map_comp, Functor.mapIso_hom] using congrArg (fun m => E.map m) hp
  · simpa only [Functor.map_comp, Functor.mapIso_hom] using congrArg (fun m => E.map m) hq
  · simpa only [Functor.map_comp, Functor.mapIso_hom] using congrArg (fun m => E.map m) hf
  · simpa only [Functor.map_comp, Functor.mapIso_hom] using congrArg (fun m => E.map m) hg

variable (K : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]

/-- Scalar extension preserves a localized pullback when its first cospan
leg is quasi-étale. The recognized strong model supplies quotient smallness. -/
theorem localizedFunctor_isPullback_of_quasiEtale
    {P A B X : LocalizedCategory.{u, v, v} (K := K)}
    {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ X} {g : B ⟶ X}
    (hf : quasiEtale f) (h : IsPullback p q f g) :
    IsPullback ((localizedFunctor K L).map p) ((localizedFunctor K L).map q)
      ((localizedFunctor K L).map f) ((localizedFunctor K L).map g) := by
  obtain ⟨A₀, X₀, f₀, hf₀, ⟨e⟩⟩ := hf
  let eA₀ : localizationFunctor.obj (ofSaturation A₀) ≅ A := Arrow.leftFunc.mapIso e
  let eX₀ : localizationFunctor.obj (ofSaturation X₀) ≅ X := Arrow.rightFunc.mapIso e
  obtain ⟨B₀, hB₀⟩ := localizedObjectEquiv.surjective B
  change localizationFunctor.obj B₀ = B at hB₀
  subst B
  obtain ⟨φ, hφ⟩ := exists_localizedRightFraction (g ≫ eX₀.inv)
  let eB₀ := localizedQuasiIso φ.s φ.hs
  have hef : localizationFunctor.map f₀ ≫ eX₀.hom = eA₀.hom ≫ f := e.hom.w.symm
  have heg : localizationFunctor.map φ.f ≫ eX₀.hom = eB₀.hom ≫ g := by
    change localizationFunctor.map φ.f ≫ eX₀.hom = localizationFunctor.map φ.s ≫ g
    rw [← localizationFunctor_map_s_comp_localizedRightFraction φ, ← hφ]
    simp only [Category.assoc, eX₀.inv_hom_id, Category.comp_id]
  let F := recognitionMap f₀
  let G := recognitionMap φ.f
  let : Small.{v} (FibreProduct.chartSystem (geometricCompatibleMap F) (geometricCompatibleMap G)).Space :=
    small_recognition_fibreProductSpace_of_domainEtaleCharts f₀ φ.f (by
      intro y
      obtain ⟨σ, _, hσ, hfactor⟩ := hf₀.exists_local_domainEtale_charts y
      obtain ⟨V, hV, hyV⟩ := Set.mem_sUnion.mp (mem_of_mem_nhds hσ)
      obtain ⟨i, hi, hiFactor⟩ := hfactor V hV
      exact ⟨i, hi.symm ▸ hyV, by
        simpa only [Functor.map_comp, localizedDomainInclusion] using hiFactor⟩)
  let eA := (recognitionSourceIso f₀).symm ≪≫ eA₀
  let eB := (recognitionSourceIso φ.f).symm ≪≫ eB₀
  let eX := (recognitionBaseIso (ofSaturation X₀)).symm ≪≫ eX₀
  have hF : localizationFunctor.map F ≫ eX.hom = eA.hom ≫ f := by
    change localizationFunctor.map F ≫ ((recognitionBaseIso (ofSaturation X₀)).inv ≫ eX₀.hom) =
      ((recognitionSourceIso f₀).inv ≫ eA₀.hom) ≫ f
    rw [← Category.assoc, recognitionMap_localized_inverse_square f₀, Category.assoc, hef, Category.assoc]
  have hG : localizationFunctor.map G ≫ eX.hom = eB.hom ≫ g := by
    change localizationFunctor.map G ≫ ((recognitionBaseIso (ofSaturation X₀)).inv ≫ eX₀.hom) =
      ((recognitionSourceIso φ.f).inv ≫ eB₀.hom) ≫ g
    rw [← Category.assoc, recognitionMap_localized_inverse_square φ.f, Category.assoc, heg, Category.assoc]
  let p₀ := localizationFunctor.map (smallFibreProductFst F G)
  let q₀ := localizationFunctor.map (smallFibreProductSnd F G)
  let p₁ := p₀ ≫ eA.hom
  let q₁ := q₀ ≫ eB.hom
  have hp₁ : p₀ ≫ eA.hom = (Iso.refl _).hom ≫ p₁ := (Category.id_comp _).symm
  have hq₁ : q₀ ≫ eB.hom = (Iso.refl _).hom ≫ q₁ := (Category.id_comp _).symm
  have h₁ : IsPullback p₁ q₁ f g :=
    (smallFibreProduct_isPullback F G).of_iso (Iso.refl _) eA eB eX hp₁ hq₁ hF hG
  let E := localizedFunctor K L
  have hE₁ : IsPullback (E.map p₁) (E.map q₁) (E.map f) (E.map g) :=
    map_isPullback_of_iso E (localizedFunctor_smallFibreProduct_isPullback K L F G)
      (Iso.refl _) eA eB eX hp₁ hq₁ hF hG
  let eP := h₁.isoIsPullback A _ h
  apply map_isPullback_of_iso E hE₁ eP (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · exact (Category.comp_id _).trans (h₁.isoIsPullback_hom_fst A _ h).symm
  · exact (Category.comp_id _).trans (h₁.isoIsPullback_hom_snd A _ h).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Every localized pullback along an étale leg is preserved by the same
extension functor. -/
theorem localizedFunctor_isPullback_of_etale
    {P A B X : LocalizedCategory.{u, v, v} (K := K)}
    {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ X} {g : B ⟶ X}
    (hf : etale f) (h : IsPullback p q f g) :
    IsPullback ((localizedFunctor K L).map p) ((localizedFunctor K L).map q)
      ((localizedFunctor K L).map f) ((localizedFunctor K L).map g) :=
  localizedFunctor_isPullback_of_quasiEtale K L (etale_le_quasiEtale f hf) h

end Langlands.Analytic.AffinoidAtlasPresentation.GroundFieldExtension
