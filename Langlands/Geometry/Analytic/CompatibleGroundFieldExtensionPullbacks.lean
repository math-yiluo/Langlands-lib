import Langlands.CategoryTheory.CoGrothendieckFibrePullbacks
import Langlands.Geometry.Analytic.CompatibleGroundFieldExtensionProperties
import Langlands.Geometry.Analytic.GroundFieldExtensionQuasiEtalePullbacks
import Langlands.Geometry.Analytic.LocalizedGroundFieldExtensionPoints

/-! # Pullbacks and points under compatible scalar extension -/

noncomputable section

universe u v

open _root_.CategoryTheory _root_.CategoryTheory.Limits

namespace Langlands.Analytic.CompleteUltrametricField

open AffinoidAtlasPresentation.GroundFieldExtension
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField
open IndexedAffinoidAtlas.GroundFieldExtension
open PresentedAffinoidAlgebra.GroundFieldExtension
open CompatibleAtlasPresentation (localizedSaturationFunctor)
open SaturatedAtlasPresentation (quasiEtale)

variable {K L : CompleteUltrametricField.{u}} (e : K ⟶ L)

/-- Compatible scalar extension preserves a pullback square whose first cospan
leg is quasi-étale on saturated presentations. -/
theorem localizedExtend_isPullback_of_quasiEtale
    {P A B X : K.CompatibleAnalyticCategory.{u, v}}
    {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ X} {g : B ⟶ X}
    (hf : quasiEtale ((localizedSaturationFunctor (K := K.carrier)).map f))
    (h : IsPullback p q f g) :
    IsPullback ((localizedExtend e).map p) ((localizedExtend e).map q)
      ((localizedExtend e).map f) ((localizedExtend e).map g) := by
  let _ := e.normedAlgebra
  let S : K.CompatibleAnalyticCategory.{u, v} ⥤ _ := localizedSaturationFunctor (K := K.carrier)
  let S' : L.CompatibleAnalyticCategory.{u, v} ⥤ _ := localizedSaturationFunctor (K := L.carrier)
  let α := localizedSaturationExtendIso.{u, v} e
  have h₁ : IsPullback (S.map p) (S.map q) (S.map f) (S.map g) := h.map S
  have h₂ := localizedFunctor_isPullback_of_quasiEtale K.carrier L.carrier hf h₁
  have h₃ : IsPullback (S'.map ((localizedExtend e).map p)) (S'.map ((localizedExtend e).map q))
      (S'.map ((localizedExtend e).map f)) (S'.map ((localizedExtend e).map g)) :=
    h₂.of_iso (α.app P) (α.app A) (α.app B) (α.app X) (α.hom.naturality p)
      (α.hom.naturality q) (α.hom.naturality f) (α.hom.naturality g)
  exact h₃.of_map S' (by rw [← Functor.map_comp, ← Functor.map_comp, h.w])

private theorem exists_chartwisePoint {A B : AffinoidAtlasPresentation.{u, max u v, max u v} K}
    [NormedAlgebra K L] (f : AffinoidAtlasPresentation.CompatibleStrongHom A B) (y : A.space)
    (x : (chartSystem K L B.atlas).Space) (h : f.baseMap y = projection K L B.atlas x) :
    ∃ z : (chartSystem K L A.atlas).Space, projection K L A.atlas z = y ∧
      pointMap K L f.toStrongHom f.compatible z = x := by
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.mp
    (A.atlas.isNet_chartFamily.1.covers.symm ▸ Set.mem_univ y)
  obtain ⟨j, hj⟩ := f.toStrongHom.target_exists i
  have hx : x ∈ Set.range ((chartSystem K L B.atlas).chart j) := by
    rw [range_chart]
    change projection K L B.atlas x ∈ Set.range (B.atlas.chart j)
    rw [← h]
    exact hj ⟨_, ⟨s, rfl⟩, rfl⟩
  obtain ⟨t, rfl⟩ := hx
  have hst : BanachSpectrum.comap (f.pullback i j hj).toBoundedRingHom s =
      spectrumProjection K L (B.atlas.algebra j) t := by
    apply (B.atlas.isEmbedding_chart j).injective
    rw [f.toStrongHom.chart_comm i j hj, ← projection_chart]
    exact h
  obtain ⟨r, hr, hr'⟩ := exists_spectrumPoint K L (f.pullback i j hj) s t hst
  refine ⟨(chartSystem K L A.atlas).chart i r, ?_, ?_⟩
  · rw [projection_chart, hr]
  · rw [pointMap_chart K L f.toStrongHom f.compatible i j hj, chartMap, hr']

/-- The arrows along which a point of the source and a point of the extended
target with equal images in the original target lift to the extended source. -/
private def liftsPoints : MorphismProperty K.CompatibleAnalyticCategory.{u, v} :=
  fun Y X f => ∀ (y : K.underlyingSpace.obj Y) (x : L.underlyingSpace.obj ((localizedExtend e).obj X)),
    K.underlyingSpace.map f y = (localizedExtendProjection e).app X x →
      ∃ z : L.underlyingSpace.obj ((localizedExtend e).obj Y),
        (localizedExtendProjection e).app Y z = y ∧
          L.underlyingSpace.map ((localizedExtend e).map f) z = x

private instance : (liftsPoints.{u, v} e).IsStableUnderComposition where
  comp_mem {Z Y X} f g hf hg y x h := by
    rw [Functor.map_comp, TopCat.comp_app] at h
    obtain ⟨w, hw, hwx⟩ := hg (K.underlyingSpace.map f y) x h
    obtain ⟨z, hz, hzw⟩ := hf y w hw.symm
    refine ⟨z, hz, ?_⟩
    rw [Functor.map_comp, Functor.map_comp, TopCat.comp_app, hzw, hwx]

private theorem projection_naturality {Y X : K.CompatibleAnalyticCategory.{u, v}} (f : Y ⟶ X)
    (z : L.underlyingSpace.obj ((localizedExtend e).obj Y)) :
    (localizedExtendProjection e).app X (L.underlyingSpace.map ((localizedExtend e).map f) z) =
      K.underlyingSpace.map f ((localizedExtendProjection e).app Y z) := by
  have h := (localizedExtendProjection e).naturality f
  exact congrArg (fun m => m z) h

private theorem liftsPoints_inv {Y X : K.CompatibleAnalyticCategory.{u, v}} (i : Y ≅ X) :
    liftsPoints e i.inv := by
  intro y x h
  refine ⟨L.underlyingSpace.map ((localizedExtend e).map i.hom) x, ?_, ?_⟩
  · rw [projection_naturality, ← h, ← TopCat.comp_app, ← Functor.map_comp, i.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl
  · rw [← TopCat.comp_app, ← Functor.map_comp, ← Functor.map_comp, i.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl

private theorem liftsPoints_localizationFunctor {A B : K.CompatibleCategory.{u, v}}
    (g : A ⟶ B) :
    liftsPoints e ((CompatibleAtlasPresentation.localizationFunctor).map g) := by
  let _ := e.normedAlgebra
  intro y x h
  rw [CompatibleAtlasPresentation.localizedSpaceFunctor_map] at h
  change g.baseMap y = projection K L B.presentation.atlas x at h
  obtain ⟨z, hz, hx⟩ := exists_chartwisePoint g y x h
  refine ⟨z, hz, ?_⟩
  rw [localizedExtend_map]
  exact hx

private theorem liftsPoints_eq_top : liftsPoints.{u, v} e = ⊤ :=
  Localization.Construction.morphismProperty_eq_top'
    (W := CompatibleAtlasPresentation.quasiIsomorphisms (K := K.carrier)) (liftsPoints e)
    (fun _ _ g => liftsPoints_localizationFunctor e g) (fun _ _ i _ => liftsPoints_inv e i)

/-- A point of the source and a point of the scalar-extended target with equal
images in the original target lift to the scalar-extended source. -/
theorem exists_localizedExtendPoint {Y X : K.CompatibleAnalyticCategory.{u, v}} (f : Y ⟶ X)
    (y : K.underlyingSpace.obj Y) (x : L.underlyingSpace.obj ((localizedExtend e).obj X))
    (h : K.underlyingSpace.map f y = (localizedExtendProjection e).app X x) :
    ∃ z : L.underlyingSpace.obj ((localizedExtend e).obj Y),
      (localizedExtendProjection e).app Y z = y ∧
        L.underlyingSpace.map ((localizedExtend e).map f) z = x := by
  have hf : liftsPoints e f := by
    rw [liftsPoints_eq_top]
    trivial
  exact hf y x h

end Langlands.Analytic.CompleteUltrametricField

namespace Langlands.Analytic.SpaceOverField

open Opposite CompleteUltrametricField
open CompatibleAtlasPresentation (localizedSaturationFunctor)
open SaturatedAtlasPresentation (quasiEtale)

/-- A pullback square of analytic spaces over one field whose first cospan leg
is quasi-étale on saturated presentations remains a pullback among analytic
spaces with varying fields. -/
theorem fibreInclusion_isPullback_of_quasiEtale {K : CompleteUltrametricField.{u}}
    {P A B X : K.CompatibleAnalyticCategory.{u, v}}
    {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ X} {g : B ⟶ X}
    (hf : quasiEtale ((localizedSaturationFunctor (K := K.carrier)).map f))
    (h : IsPullback p q f g) :
    IsPullback ((Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor.{u, v} (op K)).map p)
      ((Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor.{u, v} (op K)).map q)
      ((Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor.{u, v} (op K)).map f)
      ((Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor.{u, v} (op K)).map g) :=
  Langlands.CategoryTheory.CoGrothendieck.isPullback_ι_map h.w
    (fun _ s => localizedExtend_isPullback_of_quasiEtale s.unop hf h)

end Langlands.Analytic.SpaceOverField
