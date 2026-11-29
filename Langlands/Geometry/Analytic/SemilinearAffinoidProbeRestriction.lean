import Langlands.Geometry.Analytic.FixedFieldNormalization
import Langlands.Geometry.Analytic.GroundFieldExtensionDomainEmbeddings
import Langlands.Geometry.Analytic.InvariantAnalyticDomains
import Langlands.Geometry.Analytic.LocalizedGroundFieldSaturationComparison
import Langlands.Geometry.Analytic.SemilinearAnalyticContinuity

/-! # Restriction of semilinear automorphisms to affinoid probes -/

noncomputable section

open CategoryTheory Set
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.CompleteUltrametricField
open Langlands.Analytic.SaturatedAtlasPresentation (IsAffinoidDomainEmbedding)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

variable {K L : CompleteUltrametricField.{u}}

/-- Postcomposition by a map in the target fibre acts through scalar extension
on the analytic component. -/
theorem homMk_comp_fixedField (e : K ⟶ L)
    {A B : K.CompatibleAnalyticCategory.{u, v}} {Z : L.CompatibleAnalyticCategory.{u, v}}
    (f : Z ⟶ (localizedExtend e).obj A) (j : A ⟶ B) :
    homMk (Y := withField L Z) (X := withField K A) e f ≫ (fixedFieldAnalyticInclusion K).map j =
      homMk (Y := withField L Z) (X := withField K B) e (f ≫ (localizedExtend e).map j) := by
  let E := localizedExtend.{u, v} e
  let μ := (localizedExtendComp (𝟙 K) e).app B
  let η := E.mapIso ((localizedExtendId K).app B)
  let h := congrArg (fun d => (localizedExtend.{u, v} d).obj B) (Category.id_comp e)
  have he : μ ≪≫ η = eqToIso h := Iso.ext (localizedExtend_id_left e B)
  have hi : η.inv ≫ μ.inv = eqToHom h.symm :=
    congrArg Iso.inv he
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (congrArg Quiver.Hom.op (Category.id_comp e)) ?_
  change f ≫ E.map (j ≫ (localizedExtendId K).inv.app B) ≫ μ.inv =
    (f ≫ E.map j) ≫ eqToHom h.symm
  simp only [Functor.map_comp, Category.assoc]
  change f ≫ E.map j ≫ η.inv ≫ μ.inv = f ≫ E.map j ≫ eqToHom h.symm
  rw [hi]

/-- Precomposition by a map in the source fibre is ordinary analytic
composition on the analytic component. -/
theorem fixedField_comp_homMk (e : K ⟶ L)
    {B : K.CompatibleAnalyticCategory.{u, v}} {Y Z : L.CompatibleAnalyticCategory.{u, v}}
    (j : Z ⟶ Y) (f : Y ⟶ (localizedExtend e).obj B) :
    (fixedFieldAnalyticInclusion L).map j ≫ homMk (Y := withField L Y) (X := withField K B) e f =
      homMk (Y := withField L Z) (X := withField K B) e (j ≫ f) := by
  let μ := (localizedExtendComp e (𝟙 L)).app B
  let η := (localizedExtendId L).app ((localizedExtend e).obj B)
  let h := congrArg (fun d => (localizedExtend.{u, v} d).obj B) (Category.comp_id e)
  have he : μ ≪≫ η = eqToIso h := Iso.ext (localizedExtend_id_right e B)
  have hi : η.inv ≫ μ.inv = eqToHom h.symm := congrArg Iso.inv he
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (congrArg Quiver.Hom.op (Category.comp_id e)) ?_
  change (j ≫ (localizedExtendId L).inv.app Y) ≫ (localizedExtend (𝟙 L)).map f ≫ μ.inv =
    (j ≫ f) ≫ eqToHom h.symm
  rw [Category.assoc j, ← Category.assoc ((localizedExtendId L).inv.app Y),
    ← (localizedExtendId L).inv.naturality f]
  simp only [Functor.id_obj, Functor.id_map, Category.assoc]
  change j ≫ f ≫ η.inv ≫ μ.inv = j ≫ f ≫ eqToHom h.symm
  rw [hi]

private theorem projection_bijective (e : K ⟶ L) [IsIso e]
    (A : K.CompatibleAnalyticCategory.{u, v}) :
    Function.Bijective ((localizedExtendProjection e).app A) := by
  let i := scalarExtensionIso (withField K A) e
  have h : underlyingSpaceFunctor.map i.hom = (localizedExtendProjection e).app A := by
    change L.underlyingSpace.map (𝟙 ((localizedExtend e).obj A)) ≫
      (localizedExtendProjection e).app A = _
    rw [L.underlyingSpace.map_id, Category.id_comp]
  rw [← h]
  exact (TopCat.homeoOfIso (underlyingSpaceFunctor.mapIso i)).bijective

private theorem range_localizedExtend_map (e : K ⟶ L) [IsIso e]
    {A B : K.CompatibleAnalyticCategory.{u, v}} (j : A ⟶ B) :
    range (L.underlyingSpace.map ((localizedExtend e).map j)) =
      (localizedExtendProjection e).app B ⁻¹' range (K.underlyingSpace.map j) := by
  let p := localizedExtendProjection e
  have h (x : L.underlyingSpace.obj ((localizedExtend e).obj A)) :
      p.app B (L.underlyingSpace.map ((localizedExtend e).map j) x) =
        K.underlyingSpace.map j (p.app A x) :=
    congrArg (fun f : _ ⟶ K.underlyingSpace.obj B => f x) (p.naturality j)
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨p.app A x, (h x).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := (projection_bijective e A).surjective x
    exact ⟨z, (projection_bijective e B).injective ((h z).trans (hz ▸ hx))⟩

private theorem saturation_map_underlying {A B : L.CompatibleAnalyticCategory.{u, v}}
    (f : A ⟶ B) :
    SaturatedAtlasPresentation.localizedSpaceFunctor.map (localizedSaturationFunctor.map f) =
      L.underlyingSpace.map f :=
  Functor.congr_hom CompatibleAtlasPresentation.localizedSaturationFunctor_spaceFunctor f

open SaturatedAtlasPresentation in
private theorem affinoidDomainEmbedding_mono
    {A B : LocalizedCategory.{u, max u v, max u v} (K := L.carrier)}
    {j : A ⟶ B} (hj : IsAffinoidDomainEmbedding j) : Mono j := by
  obtain ⟨i, b, rfl⟩ := hj
  infer_instance

open SaturatedAtlasPresentation in
private theorem exists_affinoidDomainLift
    {A B Z : LocalizedCategory.{u, max u v, max u v} (K := L.carrier)}
    {j : A ⟶ B} (hj : IsAffinoidDomainEmbedding j) (f : Z ⟶ B)
    (hf : ∀ x, localizedSpaceFunctor.map f x ∈ range (localizedSpaceFunctor.map j)) :
    ∃ g : Z ⟶ A, g ≫ j = f := by
  obtain ⟨S, rfl⟩ := localizedObjectEquiv.surjective B
  obtain ⟨i, b, rfl⟩ := hj
  let D := S.chartDomain i
  have h (x : localizedSpaceFunctor.obj Z) : localizedSpaceFunctor.map f x ∈ D.carrier := by
    obtain ⟨y, hy⟩ := hf x
    change localizedSpaceFunctor.map (b.hom ≫ S.localizedDomainInclusion D) y =
      localizedSpaceFunctor.map f x at hy
    let z : D.carrier := localizedSpaceFunctor.map b.hom y
    have hz : localizedSpaceFunctor.map (b.hom ≫ S.localizedDomainInclusion D) y = z.val :=
      (congrArg (fun p : localizedSpaceFunctor.obj A ⟶
        localizedSpaceFunctor.obj (localizationFunctor.obj S) => p y)
        (localizedSpaceFunctor.map_comp b.hom (S.localizedDomainInclusion D))).trans
          (S.localizedSpaceFunctor_map_localizedDomainInclusion D z)
    exact (hz.symm.trans hy) ▸ z.property
  obtain ⟨g, hg⟩ := exists_localizedDomainLift D f h
  refine ⟨g ≫ b.inv, ?_⟩
  change (g ≫ b.inv) ≫ b.hom ≫ S.localizedDomainInclusion D = f
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hg

private abbrev saturatedExtendedMap (e : K ⟶ L)
    {A B : K.CompatibleAnalyticCategory.{u, v}} (j : A ⟶ B) :=
  letI := e.normedAlgebra
  (AffinoidAtlasPresentation.GroundFieldExtension.localizedFunctor K L).map
    (localizedSaturationFunctor.map j)

private theorem saturation_map_localizedExtend_comp_inv (e : K ⟶ L)
    {A B : K.CompatibleAnalyticCategory.{u, v}} (j : A ⟶ B) :
    letI := e.normedAlgebra
    localizedSaturationFunctor.map ((localizedExtend e).map j) ≫
        ((localizedSaturationExtendIso e).app B).inv =
      ((localizedSaturationExtendIso e).app A).inv ≫ saturatedExtendedMap e j := by
  let := e.normedAlgebra
  let b := localizedSaturationExtendIso e
  let t := localizedSaturationFunctor.map ((localizedExtend e).map j)
  have hn : saturatedExtendedMap e j ≫ (b.app B).hom = (b.app A).hom ≫ t :=
    b.hom.naturality j
  calc
    t ≫ (b.app B).inv = (b.app A).inv ≫ ((b.app A).hom ≫ t) ≫ (b.app B).inv := by simp
    _ = (b.app A).inv ≫ saturatedExtendedMap e j := by rw [← hn]; simp

private theorem isAffinoidDomainEmbedding_saturatedExtendedMap (e : K ⟶ L)
    {A B : K.CompatibleAnalyticCategory.{u, v}} {j : A ⟶ B}
    (hj : IsAffinoidDomainEmbedding (localizedSaturationFunctor.map j)) :
    IsAffinoidDomainEmbedding (saturatedExtendedMap e j) := by
  let := e.normedAlgebra
  exact AffinoidAtlasPresentation.GroundFieldExtension.isAffinoidDomainEmbedding_localizedFunctor_map
    K L hj

private theorem mono_localizedExtend_map (e : K ⟶ L)
    {A B : K.CompatibleAnalyticCategory.{u, v}} {j : A ⟶ B}
    (hj : IsAffinoidDomainEmbedding (localizedSaturationFunctor.map j)) :
    Mono ((localizedExtend e).map j) := by
  let := e.normedAlgebra
  let b := localizedSaturationExtendIso e
  have := affinoidDomainEmbedding_mono (isAffinoidDomainEmbedding_saturatedExtendedMap e hj)
  have : Mono (localizedSaturationFunctor.map ((localizedExtend e).map j) ≫ (b.app B).inv) := by
    rw [saturation_map_localizedExtend_comp_inv e j]
    infer_instance
  have := mono_of_mono (localizedSaturationFunctor.map ((localizedExtend e).map j)) (b.app B).inv
  exact (localizedSaturationFunctor (K := L.carrier)).mono_of_mono_map this

private theorem exists_localizedExtend_lift (e : K ⟶ L)
    {A B : K.CompatibleAnalyticCategory.{u, v}} {Z : L.CompatibleAnalyticCategory.{u, v}}
    {j : A ⟶ B} (hj : IsAffinoidDomainEmbedding (localizedSaturationFunctor.map j))
    (f : Z ⟶ (localizedExtend e).obj B)
    (hf : ∀ x, L.underlyingSpace.map f x ∈ range
      (L.underlyingSpace.map ((localizedExtend e).map j))) :
    ∃ g : Z ⟶ (localizedExtend e).obj A, g ≫ (localizedExtend e).map j = f := by
  let := e.normedAlgebra
  let b := localizedSaturationExtendIso e
  let T := SaturatedAtlasPresentation.localizedSpaceFunctor (K := L.carrier)
  let S : L.CompatibleAnalyticCategory.{u, v} ⥤ _ := localizedSaturationFunctor
  let j' := saturatedExtendedMap e j
  let f' := S.map f ≫ (b.app B).inv
  have hcomp : S.map ((localizedExtend e).map j) ≫ (b.app B).inv = (b.app A).inv ≫ j' :=
    saturation_map_localizedExtend_comp_inv e j
  have hf' (x : T.obj (S.obj Z)) : T.map f' x ∈ range (T.map j') := by
    obtain ⟨y, hy⟩ := hf x
    let y' : T.obj (S.obj ((localizedExtend e).obj A)) := y
    let t := S.map ((localizedExtend e).map j)
    let W := T.obj ((localizedSaturationFunctor ⋙
      AffinoidAtlasPresentation.GroundFieldExtension.localizedFunctor K L).obj B)
    have hy' : T.map t y' = T.map (S.map f) x := by
      change T.map (S.map ((localizedExtend e).map j)) y' = T.map (S.map f) x
      rw [saturation_map_underlying, saturation_map_underlying]
      exact hy
    refine ⟨T.map (b.app A).inv y', ?_⟩
    calc
      T.map j' (T.map (b.app A).inv y') = T.map ((b.app A).inv ≫ j') y' :=
        (congrArg (fun p : T.obj (S.obj ((localizedExtend e).obj A)) ⟶ W =>
          p y') (T.map_comp (b.app A).inv j')).symm
      _ = T.map (t ≫ (b.app B).inv) y' :=
        congrArg (fun p : T.obj (S.obj ((localizedExtend e).obj A)) ⟶ W =>
          p y') (congrArg T.map hcomp.symm)
      _ = T.map (b.app B).inv (T.map t y') :=
        congrArg (fun p : T.obj (S.obj ((localizedExtend e).obj A)) ⟶ W =>
          p y') (T.map_comp t (b.app B).inv)
      _ = T.map (b.app B).inv (T.map (S.map f) x) :=
        congrArg (fun p : T.obj (S.obj ((localizedExtend e).obj B)) =>
          T.map (b.app B).inv p) hy'
      _ = T.map f' x :=
        (congrArg (fun p : T.obj (S.obj Z) ⟶ W => p x) (T.map_comp _ _)).symm
  obtain ⟨g', hg'⟩ :=
    exists_affinoidDomainLift (isAffinoidDomainEmbedding_saturatedExtendedMap e hj) f' hf'
  let g := S.preimage (g' ≫ (b.app A).hom)
  refine ⟨g, S.map_injective ?_⟩
  rw [S.map_comp, Functor.map_preimage]
  apply (cancel_mono (b.app B).inv).mp
  rw [Category.assoc, hcomp, Category.assoc, Iso.hom_inv_id_assoc]
  exact hg'

private theorem mono_fixedFieldInclusion_map
    {A B : K.CompatibleAnalyticCategory.{u, v}} {j : A ⟶ B}
    (hj : IsAffinoidDomainEmbedding (localizedSaturationFunctor.map j)) :
    Mono ((fixedFieldAnalyticInclusion K).map j) := by
  constructor
  intro Z f g h
  obtain ⟨b, f⟩ := f
  obtain ⟨c, g⟩ := g
  change Z.space ⟶ (localizedExtend b.unop).obj A at f
  change Z.space ⟶ (localizedExtend c.unop).obj A at g
  have hcomp :=
    (homMk_comp_fixedField b.unop f j).symm.trans (h.trans (homMk_comp_fixedField c.unop g j))
  have hb : b = c := congrArg (fun k : Z ⟶ withField K B => k.base) hcomp
  subst c
  have hg := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hcomp |>.2
  change f ≫ (localizedExtend b.unop).map j =
    (g ≫ (localizedExtend b.unop).map j) ≫ eqToHom _ at hg
  have := mono_localizedExtend_map b.unop hj
  have he : f = g := by
    simpa only [eqToHom_refl, Category.comp_id, cancel_mono] using hg
  cases he
  rfl

private theorem exists_semilinearFactor
    {A B : K.CompatibleAnalyticCategory.{u, v}} {Z : L.CompatibleAnalyticCategory.{u, v}}
    {j : A ⟶ B} (hj : IsAffinoidDomainEmbedding (localizedSaturationFunctor.map j))
    (f : withField L Z ⟶ withField K B) [IsIso (fieldMap f)]
    (hf : ∀ x, underlyingMap f x ∈ range (underlyingMap ((fixedFieldAnalyticInclusion K).map j))) :
    ∃ g : withField L Z ⟶ withField K A,
      fieldMap g = fieldMap f ∧ g ≫ (fixedFieldAnalyticInclusion K).map j = f := by
  let e := fieldMap f
  let a := analyticMap f
  have hpoints : underlyingMap ((fixedFieldAnalyticInclusion K).map j) =
      K.underlyingSpace.map j := underlyingSpaceFunctor_map_fixedFieldAnalyticInclusion j
  have h (x : L.underlyingSpace.obj Z) : L.underlyingSpace.map a x ∈
      range (L.underlyingSpace.map ((localizedExtend e).map j)) := by
    rw [range_localizedExtend_map]
    change underlyingMap f x ∈ range (K.underlyingSpace.map j)
    rw [← hpoints]
    exact hf x
  obtain ⟨g, hg⟩ := exists_localizedExtend_lift e hj a h
  refine ⟨homMk e g, rfl, ?_⟩
  rw [homMk_comp_fixedField, hg]
  rfl

namespace SemilinearAffinoidProbe

open CompatibleAtlasPresentation (localizationFunctor)

variable {X : SpaceOverField.{u, v}} (U : SemilinearAffinoidProbe X)

/-- A probe inclusion is monic in the varying-field category. -/
theorem mono_arrow : Mono U.arrow :=
  mono_fixedFieldInclusion_map U.isAffinoidDomain

private theorem exists_restrictedHom (σ : X ⟶ X) [IsIso σ]
    (hσ : MapsTo (underlyingMap σ) (range (underlyingMap U.arrow))
      (range (underlyingMap U.arrow))) :
    ∃ f : withField X.field (localizationFunctor.obj U.atlas) ⟶
        withField X.field (localizationFunctor.obj U.atlas),
      fieldMap f = fieldMap σ ∧ f ≫ U.arrow = U.arrow ≫ σ := by
  have : IsIso (fieldMap σ) := inferInstanceAs (IsIso (fieldProjection.map σ).unop)
  have : IsIso (fieldMap (U.arrow ≫ σ)) := by
    rw [fieldMap_comp]
    change IsIso (fieldMap σ ≫ 𝟙 _)
    infer_instance
  have hp (x : underlyingSpaceFunctor.obj (withField X.field (localizationFunctor.obj U.atlas))) :
      underlyingMap (U.arrow ≫ σ) x ∈ range (underlyingMap U.arrow) := by
    have h := congrArg (fun k : _ ⟶ underlyingSpaceFunctor.obj X => k x)
      (underlyingSpaceFunctor.map_comp U.arrow σ)
    change underlyingMap (U.arrow ≫ σ) x = underlyingMap σ (underlyingMap U.arrow x) at h
    exact h.symm ▸ hσ (mem_range_self x)
  obtain ⟨f, hf, hcomm⟩ := exists_semilinearFactor U.isAffinoidDomain (U.arrow ≫ σ) hp
  refine ⟨f, hf.trans ?_, hcomm⟩
  exact Category.comp_id (fieldMap σ)

private theorem mapsTo_inverse_of_image_eq (σ : Aut X)
    (hσ : underlyingMap σ.asIso.hom '' range (underlyingMap U.arrow) =
      range (underlyingMap U.arrow)) :
    MapsTo (underlyingMap σ.asIso.inv) (range (underlyingMap U.arrow))
      (range (underlyingMap U.arrow)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hσ.symm ▸ hx
  let e := TopCat.homeoOfIso (underlyingSpaceFunctor.mapIso σ.asIso)
  change e.symm (e y) ∈ range (underlyingMap U.arrow)
  simpa only [e.symm_apply_apply] using hy

/-- An automorphism preserving the image of a probe restricts to an analytic
automorphism of that probe, with the same coefficient isomorphism. -/
theorem exists_restriction (σ : Aut X)
    (hσ : underlyingMap σ.asIso.hom '' range (underlyingMap U.arrow) =
      range (underlyingMap U.arrow)) :
    ∃ a : Aut (withField X.field (localizationFunctor.obj U.atlas)),
      a.asIso.hom ≫ U.arrow = U.arrow ≫ σ.asIso.hom ∧
      fieldMap a.asIso.hom = fieldMap σ.asIso.hom := by
  have hforward : MapsTo (underlyingMap σ.asIso.hom) (range (underlyingMap U.arrow))
      (range (underlyingMap U.arrow)) := fun _ hx => hσ ▸ mem_image_of_mem _ hx
  obtain ⟨f, hf, hcomm⟩ := U.exists_restrictedHom σ.asIso.hom hforward
  obtain ⟨g, _, hcomm'⟩ := U.exists_restrictedHom σ.asIso.inv
    (U.mapsTo_inverse_of_image_eq σ hσ)
  have := U.mono_arrow
  refine ⟨Aut.of ⟨f, g, ?_, ?_⟩, hcomm, hf⟩
  · apply (cancel_mono U.arrow).mp
    rw [Category.assoc, hcomm', ← Category.assoc f U.arrow, hcomm, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply (cancel_mono U.arrow).mp
    rw [Category.assoc, hcomm, ← Category.assoc g U.arrow, hcomm', Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- Restrict a semilinear automorphism to an affinoid probe with invariant
image. -/
def restriction (σ : Aut X)
    (hσ : underlyingMap σ.asIso.hom '' range (underlyingMap U.arrow) =
      range (underlyingMap U.arrow)) :
    Aut (withField X.field (localizationFunctor.obj U.atlas)) :=
  (U.exists_restriction σ hσ).choose

theorem restriction_comm (σ : Aut X)
    (hσ : underlyingMap σ.asIso.hom '' range (underlyingMap U.arrow) =
      range (underlyingMap U.arrow)) :
    (U.restriction σ hσ).asIso.hom ≫ U.arrow = U.arrow ≫ σ.asIso.hom :=
  (U.exists_restriction σ hσ).choose_spec.1

theorem fieldMap_restriction (σ : Aut X)
    (hσ : underlyingMap σ.asIso.hom '' range (underlyingMap U.arrow) =
      range (underlyingMap U.arrow)) :
    fieldMap (U.restriction σ hσ).asIso.hom = fieldMap σ.asIso.hom :=
  (U.exists_restriction σ hσ).choose_spec.2

/-- The restriction square determines the automorphism of the probe. -/
theorem restriction_unique (σ : Aut X)
    (hσ : underlyingMap σ.asIso.hom '' range (underlyingMap U.arrow) =
      range (underlyingMap U.arrow))
    (a : Aut (withField X.field (localizationFunctor.obj U.atlas)))
    (ha : a.asIso.hom ≫ U.arrow = U.arrow ≫ σ.asIso.hom) :
    a = U.restriction σ hσ := by
  have := U.mono_arrow
  exact Aut.ext (Iso.ext ((cancel_mono U.arrow).mp (ha.trans (U.restriction_comm σ hσ).symm)))

end SemilinearAffinoidProbe

end Langlands.Analytic.SpaceOverField
