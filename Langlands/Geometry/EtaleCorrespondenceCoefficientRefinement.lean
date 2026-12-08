import Langlands.Geometry.EtaleCanonicalCoefficientDiagram
import Langlands.Geometry.EtaleInverseImageSquareLaws
import Mathlib.LinearAlgebra.Trace

/-! # Local Frobenius operators under refinement of the correspondence -/

noncomputable section

namespace Langlands.Geometry.EtaleCorrespondenceCoefficientRefinement

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleInverseImage
open scoped TensorProduct

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {𝒪 : Type u} [CommRing 𝒪]
variable {X C C' Z : Scheme.{u}} {c₁ c₂ : C ⟶ X}
variable {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪}

local notation "I[" f "]" => inverseImage f 𝒪
local notation "compIso[" f "," g "]" => inverseImageComp 𝒪 f g

/-- Pull back a correspondence coefficient map along a refinement of both legs. -/
def refinedCoefficient (π : C' ⟶ C) (v : S ⋙ I[c₂] ⟶ S ⋙ I[c₁]) :
    S ⋙ I[π ≫ c₂] ⟶ S ⋙ I[π ≫ c₁] :=
  Functor.whiskerLeft S (compIso[c₂, π]).inv ≫
    Functor.whiskerRight v I[π] ≫
    Functor.whiskerLeft S (compIso[c₁, π]).hom

/-- On the pullback along a point of the refined correspondence, compare a
refined leg with the original leg at the projected point. -/
def refinementPointIso (S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) (c : C ⟶ X)
    (π : C' ⟶ C) (z : Z ⟶ C') :
    (S ⋙ I[π ≫ c]) ⋙ I[z] ≅ (S ⋙ I[c]) ⋙ I[z ≫ π] :=
  isoWhiskerRight
      (isoWhiskerLeft S (compIso[c, π]).symm ≪≫ (Functor.associator S I[c] I[π]).symm)
      I[z] ≪≫
    Functor.associator (S ⋙ I[c]) I[π] I[z] ≪≫
    isoWhiskerLeft (S ⋙ I[c]) (compIso[π, z])

private theorem refinementPointIso_hom_app (c : C ⟶ X) (π : C' ⟶ C)
    (z : Z ⟶ C') (n : ℕᵒᵖ) :
    (refinementPointIso S c π z).hom.app n =
      I[z].map ((compIso[c, π]).inv.app (S.obj n)) ≫
        (compIso[π, z]).hom.app (I[c].obj (S.obj n)) := by
  simp only [refinementPointIso, Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom,
    isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Functor.comp_obj,
    Category.comp_id, Category.id_comp]

private theorem refinementPointIso_comp (c : C ⟶ X) (π : C' ⟶ C)
    (z : Z ⟶ C') (n : ℕᵒᵖ) :
    (refinementPointIso S c π z).hom.app n ≫ (compIso[c, z ≫ π]).hom.app (S.obj n) ≫
        (inverseImageCongr 𝒪 (Category.assoc z π c)).hom.app (S.obj n) =
      (compIso[π ≫ c, z]).hom.app (S.obj n) := by
  have h := congrArg (fun t => t.app (S.obj n)) (inverseImageComp_assoc 𝒪 c π z)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp, Category.assoc] at h
  rw [refinementPointIso_hom_app, Category.assoc, ← h, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, (I[z]).map_id, Category.id_comp]

@[reassoc]
private theorem refinedCoefficient_naturality (π : C' ⟶ C)
    (v : S ⋙ I[c₂] ⟶ S ⋙ I[c₁]) (z : Z ⟶ C') (n : ℕᵒᵖ) :
    I[z].map ((refinedCoefficient π v).app n) ≫ (refinementPointIso S c₁ π z).hom.app n =
      (refinementPointIso S c₂ π z).hom.app n ≫ I[z ≫ π].map (v.app n) := by
  simp only [refinedCoefficient, refinementPointIso_hom_app, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp, Category.assoc]
  rw [← (I[z]).map_comp_assoc ((compIso[c₁, π]).hom.app (S.obj n))
    ((compIso[c₁, π]).inv.app (S.obj n)), Iso.hom_inv_id_app, (I[z]).map_id,
    Category.id_comp]
  have hn := (compIso[π, z]).hom.naturality (v.app n)
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  rw [hn]

@[reassoc]
private theorem inverseImageSquare_refinement (F : X ⟶ X) (π : C' ⟶ C)
    (z : Z ⟶ C') (h : (z ≫ π) ≫ c₁ = ((z ≫ π) ≫ c₂) ≫ F)
    (h' : z ≫ (π ≫ c₁) = (z ≫ (π ≫ c₂)) ≫ F) (n : ℕᵒᵖ) :
    (refinementPointIso S c₁ π z).hom.app n ≫
        (inverseImageSquare 𝒪 c₁ F (z ≫ π) ((z ≫ π) ≫ c₂) h).hom.app (S.obj n) ≫
        (inverseImageCongr 𝒪 (Category.assoc z π c₂)).hom.app (I[F].obj (S.obj n)) =
      (inverseImageSquare 𝒪 (π ≫ c₁) F z (z ≫ (π ≫ c₂)) h').hom.app (S.obj n) := by
  apply (cancel_mono ((compIso[F, z ≫ (π ≫ c₂)]).hom.app (S.obj n))).mp
  simp only [inverseImageSquare, projectionInverseImageIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app]
  rw [inverseImageComp_congr_right_app 𝒪 F (Category.assoc z π c₂) (S.obj n)]
  simp only [Iso.inv_hom_id_app_assoc, Category.comp_id]
  rw [← refinementPointIso_comp (S := S) c₁ π z n]
  simp only [Category.assoc, inverseImageCongr_trans_app]

/-- At an agreement point, the fixed-point equation and the coefficient
transition for the endomorphism of the target compare the two leg pullbacks. -/
def pointFrobeniusPath {F : X ⟶ X} (φ : S ⋙ I[F] ⟶ S)
    (y : Z ⟶ C) (h : y ≫ c₁ = (y ≫ c₂) ≫ F) :
    (S ⋙ I[c₁]) ⋙ I[y] ⟶ (S ⋙ I[c₂]) ⋙ I[y] :=
  Functor.whiskerLeft S (inverseImageSquare 𝒪 c₁ F y (y ≫ c₂) h).hom ≫
    Functor.whiskerRight φ I[y ≫ c₂] ≫
    Functor.whiskerLeft S (compIso[c₂, y]).inv

@[reassoc]
private theorem pointFrobeniusPath_refinement_app {F : X ⟶ X} (φ : S ⋙ I[F] ⟶ S)
    (π : C' ⟶ C) (z : Z ⟶ C') (h : (z ≫ π) ≫ c₁ = ((z ≫ π) ≫ c₂) ≫ F)
    (h' : z ≫ (π ≫ c₁) = (z ≫ (π ≫ c₂)) ≫ F) (n : ℕᵒᵖ) :
    (inverseImageSquare 𝒪 (π ≫ c₁) F z (z ≫ (π ≫ c₂)) h').hom.app (S.obj n) ≫
        I[z ≫ (π ≫ c₂)].map (φ.app n) ≫
        (compIso[π ≫ c₂, z]).inv.app (S.obj n) ≫ (refinementPointIso S c₂ π z).hom.app n =
      (refinementPointIso S c₁ π z).hom.app n ≫
        (inverseImageSquare 𝒪 c₁ F (z ≫ π) ((z ≫ π) ≫ c₂) h).hom.app (S.obj n) ≫
        I[(z ≫ π) ≫ c₂].map (φ.app n) ≫ (compIso[c₂, z ≫ π]).inv.app (S.obj n) := by
  let e := compIso[c₂, z ≫ π] ≪≫ inverseImageCongr 𝒪 (Category.assoc z π c₂)
  apply (cancel_mono (e.hom.app (S.obj n))).mp
  simp only [e, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  rw [refinementPointIso_comp, Iso.inv_hom_id_app, Category.comp_id,
    Iso.inv_hom_id_app_assoc]
  have hn := (inverseImageCongr 𝒪 (Category.assoc z π c₂)).hom.naturality (φ.app n)
  simp only [Functor.comp_obj] at hn
  rw [hn, inverseImageSquare_refinement_assoc]

/-- At an agreement point and its image, the point comparison intertwines the
local operators before applying sections. -/
theorem pointOperator_refinement {F : X ⟶ X}
    (φ : S ⋙ I[F] ⟶ S) (v : S ⋙ I[c₂] ⟶ S ⋙ I[c₁]) (π : C' ⟶ C)
    (z : Z ⟶ C') (h : (z ≫ π) ≫ c₁ = ((z ≫ π) ≫ c₂) ≫ F)
    (h' : z ≫ (π ≫ c₁) = (z ≫ (π ≫ c₂)) ≫ F) :
    (pointFrobeniusPath φ z h' ≫ Functor.whiskerRight (refinedCoefficient π v) I[z]) ≫
        (refinementPointIso S c₁ π z).hom =
      (refinementPointIso S c₁ π z).hom ≫
        (pointFrobeniusPath φ (z ≫ π) h ≫ Functor.whiskerRight v I[z ≫ π]) := by
  apply NatTrans.ext
  funext n
  simp only [pointFrobeniusPath, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.assoc]
  rw [refinedCoefficient_naturality, pointFrobeniusPath_refinement_app_assoc]

/-- Isomorphic diagrams with intertwined endomorphisms have equal traces after
taking the inverse limit and extending scalars. -/
theorem trace_baseChange_limMap_eq_of_intertwines (K : Type u) [Field K] [Algebra 𝒪 K]
    {D E : ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪} (e : D ≅ E)
    (T : D ⟶ D) (U : E ⟶ E) (h : T ≫ e.hom = e.hom ≫ U) :
    LinearMap.trace K _ ((limMap T).hom.baseChange K) =
      LinearMap.trace K _ ((limMap U).hom.baseChange K) := by
  let eK : K ⊗[𝒪] ↑(limit D) ≃ₗ[K] K ⊗[𝒪] ↑(limit E) :=
    ((lim.mapIso e).toLinearEquiv).baseChange 𝒪 K
  have hl := congrArg (fun (t : D ⟶ E) => (lim.map t).hom) h
  simp only [Functor.map_comp, ModuleCat.hom_comp] at hl
  have hk := congrArg (fun t => LinearMap.baseChange K t) hl
  simp only [LinearMap.baseChange_comp] at hk
  have he : eK.conj ((limMap T).hom.baseChange K) = (limMap U).hom.baseChange K := by
    apply LinearMap.ext
    intro x
    have hx := DFunLike.congr_fun hk (eK.symm x)
    change eK (((limMap T).hom.baseChange K) (eK.symm x)) = _
    change eK (((limMap T).hom.baseChange K) (eK.symm x)) =
      ((limMap U).hom.baseChange K) (eK (eK.symm x)) at hx
    simpa only [eK.apply_symm_apply] using hx
  exact (LinearMap.trace_conj' _ eK).symm.trans (congrArg (LinearMap.trace K _) he)

end Langlands.Geometry.EtaleCorrespondenceCoefficientRefinement
