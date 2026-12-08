import Langlands.Geometry.EtaleFrobeniusCorrespondencePasting
import Langlands.Geometry.EtaleCoefficientDiagramPullback

/-! # The global Frobenius operator under successive base change -/

noncomputable section

universe u wX wY wC wR

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage EtaleTorsorTrace
open Langlands.Shimura.Coefficients
open _root_.CategoryTheory.Functor

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]

local notation "I[" f "]" => inverseImage f R

/-- The coefficient map for pullback by an endomorphism over the scheme
from which the coefficients descend. -/
def projectionCoefficient {X Y : Scheme.{u}} {p : Y ⟶ X} {J : Y ⟶ Y}
    (L : ℕᵒᵖ ⥤ ModuleSheaf X R) (h : J ≫ p = p) :
    (L ⋙ I[p]) ⋙ I[J] ⟶ L ⋙ I[p] :=
  (Functor.associator L I[p] I[J]).hom ≫
    Functor.whiskerLeft L (projectionInverseImageIso R p p J h).hom

private theorem projectionCoefficient_paste {X₀ X₁ X₂ : Scheme.{u}}
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) {p₁ : X₁ ⟶ X₀} {p₂ : X₂ ⟶ X₁}
    {J : X₂ ⟶ X₂} (h : J ≫ p₂ = p₂) (h' : J ≫ p₂ ≫ p₁ = p₂ ≫ p₁) :
    Functor.whiskerRight (correspondenceBaseChangeIso L p₁ p₂).hom I[J] ≫
      projectionCoefficient L h' =
    projectionCoefficient (L ⋙ I[p₁]) h ≫ (correspondenceBaseChangeIso L p₁ p₂).hom := by
  refine NatTrans.ext (funext fun k => ?_)
  simp only [projectionCoefficient, correspondenceBaseChangeIso, NatTrans.comp_app,
    Iso.trans_hom, Functor.isoWhiskerLeft_hom, associator_hom_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp]
  have he : projectionInverseImageIso R p₁ (p₂ ≫ p₁) p₂ rfl = inverseImageComp R p₁ p₂ := by
    simp only [projectionInverseImageIso, inverseImageCongr_refl, Iso.trans_refl]
  simpa only [he, Functor.comp_obj] using
    projectionInverseImageIso_paste R p₁ (p₂ ≫ p₁) (p₂ ≫ p₁) p₂ J p₂
      rfl h' rfl h (L.obj k)

section Global

variable {X : Scheme.{u}} {Γ : Type u} [Group Γ] [Fintype Γ]
variable (P : Action X.Etale Γ) (hP : IsFiniteGeometricTorsor X P)
variable [HasDerivedCategory.{wX} (ModuleSheaf X R)]
variable [HasDerivedCategory.{wC} (ModuleSheaf P.V.left R)]
variable [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
variable {c : P.V.left ⟶ X} {J : X ⟶ X}

private theorem pullback_naturality
    {Y : Scheme.{u}} [HasDerivedCategory.{wY} (ModuleSheaf Y R)] (g : Y ⟶ X) (i : ℕ)
    {F F' : ModuleSheaf X R} {G G' : ModuleSheaf Y R}
    (e : F ⟶ F') (d : G ⟶ G') (a : (I[g]).obj F ⟶ G) (a' : (I[g]).obj F' ⟶ G')
    (h : I[g].map e ≫ a' = a ≫ d) :
    (cohomology X R i).map e ≫ cohomologyPullbackWithCoefficients g R i a' =
      cohomologyPullbackWithCoefficients g R i a ≫ (cohomology Y R i).map d := by
  simp only [cohomologyPullbackWithCoefficients, Category.assoc]
  rw [cohomologyPullback_naturality_assoc, ← (cohomology Y R i).map_comp, h,
    (cohomology Y R i).map_comp]

/-- A map of coefficient diagrams intertwines the global operators when it
commutes with the Frobenius and correspondence coefficient maps. -/
theorem globalOperator_naturality
    {L M : ℕᵒᵖ ⥤ ModuleSheaf X R} (e : L ⟶ M)
    (φ : L ⋙ I[J] ⟶ L) (φ' : M ⋙ I[J] ⟶ M)
    (v : L ⋙ I[c] ⟶ L ⋙ I[P.V.hom]) (v' : M ⋙ I[c] ⟶ M ⋙ I[P.V.hom])
    (hφ : Functor.whiskerRight e I[J] ≫ φ' = φ ≫ e)
    (hv : Functor.whiskerRight e I[c] ≫ v' = v ≫ Functor.whiskerRight e I[P.V.hom])
    (i : ℕ) :
    globalOperator P hP i φ v ≫ Functor.whiskerRight e (cohomology X R i) =
      Functor.whiskerRight e (cohomology X R i) ≫ globalOperator P hP i φ' v' := by
  refine NatTrans.ext (funext fun k => ?_)
  have hr := congrArg (fun t => t.app k) hφ
  have hc := congrArg (fun t => t.app k) hv
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at hr hc
  have htrace := (inverseImageTrace P R hP i).naturality (e.app k)
  simp only [Functor.comp_map] at htrace
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, globalOperator_app,
    stageTrace, inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    (cohomology P.V.left R i).map_id, Category.id_comp, Category.assoc]
  rw [← htrace, ← reassoc_of% (pullback_naturality c i _ _ _ _ hc),
    ← reassoc_of% (pullback_naturality J i _ _ _ _ hr)]

private theorem globalOperator_paste_comp {X₀ X₁ C₀ C₁ : Scheme.{u}}
    {p₁ : X₁ ⟶ X₀} {p₂ : X ⟶ X₁} {q₁ : C₁ ⟶ C₀} {q₂ : P.V.left ⟶ C₁}
    {a₀ b₀ : C₀ ⟶ X₀} {a₁ b₁ : C₁ ⟶ X₁}
    (ha₁ : a₁ ≫ p₁ = q₁ ≫ a₀) (hb₁ : b₁ ≫ p₁ = q₁ ≫ b₀)
    (ha₂ : P.V.hom ≫ p₂ = q₂ ≫ a₁) (hb₂ : c ≫ p₂ = q₂ ≫ b₁)
    (ha : P.V.hom ≫ p₂ ≫ p₁ = (q₂ ≫ q₁) ≫ a₀) (hb : c ≫ p₂ ≫ p₁ = (q₂ ≫ q₁) ≫ b₀)
    (hJ : J ≫ p₂ = p₂) (hJ' : J ≫ p₂ ≫ p₁ = p₂ ≫ p₁)
    {L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R} (v : L ⋙ I[b₀] ⟶ L ⋙ I[a₀]) (i : ℕ) :
    globalOperator P hP i (projectionCoefficient (L ⋙ I[p₁]) hJ)
        (correspondenceCoefficient ha₂ hb₂ (correspondenceCoefficient ha₁ hb₁ v)) ≫
      Functor.whiskerRight (correspondenceBaseChangeIso L p₁ p₂).hom (cohomology X R i) =
    Functor.whiskerRight (correspondenceBaseChangeIso L p₁ p₂).hom (cohomology X R i) ≫
      globalOperator P hP i (projectionCoefficient L hJ') (correspondenceCoefficient ha hb v) :=
  globalOperator_naturality P hP _ _ _ _ _
    (projectionCoefficient_paste L hJ hJ') (correspondenceCoefficient_paste ha₁ hb₁ ha₂ hb₂ ha hb v) i

/-- Pulling a correspondence back twice gives the same global operator
as pulling it back along the composite, under the canonical comparison of
coefficient diagrams. The endomorphism used for Frobenius is over the
intermediate base. -/
theorem globalOperator_paste {X₀ X₁ C₀ C₁ : Scheme.{u}}
    {p₁ : X₁ ⟶ X₀} {p₂ : X ⟶ X₁} {p : X ⟶ X₀}
    {q₁ : C₁ ⟶ C₀} {q₂ : P.V.left ⟶ C₁} {q : P.V.left ⟶ C₀}
    {a₀ b₀ : C₀ ⟶ X₀} {a₁ b₁ : C₁ ⟶ X₁}
    (hp : p₂ ≫ p₁ = p) (hq : q₂ ≫ q₁ = q)
    (ha₁ : a₁ ≫ p₁ = q₁ ≫ a₀) (hb₁ : b₁ ≫ p₁ = q₁ ≫ b₀)
    (ha₂ : P.V.hom ≫ p₂ = q₂ ≫ a₁) (hb₂ : c ≫ p₂ = q₂ ≫ b₁)
    (ha : P.V.hom ≫ p = q ≫ a₀) (hb : c ≫ p = q ≫ b₀)
    (hJ : J ≫ p₂ = p₂) (hJ' : J ≫ p = p)
    {L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R} (v : L ⋙ I[b₀] ⟶ L ⋙ I[a₀]) (i : ℕ) :
    let e := Functor.associator L I[p₁] I[p₂] ≪≫
      Functor.isoWhiskerLeft L (projectionInverseImageIso R p₁ p p₂ hp)
    globalOperator P hP i (projectionCoefficient (L ⋙ I[p₁]) hJ)
        (correspondenceCoefficient ha₂ hb₂ (correspondenceCoefficient ha₁ hb₁ v)) ≫
      Functor.whiskerRight e.hom (cohomology X R i) =
    Functor.whiskerRight e.hom (cohomology X R i) ≫
      globalOperator P hP i (projectionCoefficient L hJ') (correspondenceCoefficient ha hb v) := by
  subst p q
  simpa only [correspondenceBaseChangeIso, projectionInverseImageIso, inverseImageCongr_refl,
    Iso.trans_refl] using globalOperator_paste_comp P hP ha₁ hb₁ ha₂ hb₂ ha hb hJ hJ' v i

end Global

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
