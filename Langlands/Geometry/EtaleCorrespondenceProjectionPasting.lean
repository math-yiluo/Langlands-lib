import Langlands.Geometry.EtaleCoefficientDiagramPullback
import Langlands.Geometry.EtaleFrobeniusCorrespondencePasting
import Langlands.Geometry.EtaleCorrespondenceCoefficientRefinement

/-! # Pasting coefficient pullbacks with specified composite projections -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry _root_.CategoryTheory
open Langlands.Geometry.EtaleInverseImage Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtaleCorrespondenceCoefficientRefinement

set_option autoImplicit false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

variable {R : Type u} [CommRing R]

local notation "I[" f "]" => inverseImage f R
local notation "P[" f "," j "," h "]" => projectionInverseImageIso R f _ j h

section Pasting

variable {X₀ X₁ X₂ : Scheme.{u}}
variable (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R)
variable {p₁ : X₁ ⟶ X₀} {p₂ : X₂ ⟶ X₁} {p : X₂ ⟶ X₀}

/-- The comparison from two successive coefficient pullbacks to the pullback along a
specified arrow equal to their composite. -/
def correspondenceProjectionIso (hp : p₂ ≫ p₁ = p) :
    (L ⋙ I[p₁]) ⋙ I[p₂] ≅ L ⋙ I[p] :=
  Functor.associator L I[p₁] I[p₂] ≪≫ Functor.isoWhiskerLeft L (P[p₁,p₂,hp])

@[simp]
theorem correspondenceProjectionIso_hom_app (hp : p₂ ≫ p₁ = p) (r : ℕᵒᵖ) :
    (correspondenceProjectionIso L hp).hom.app r = (P[p₁,p₂,hp]).hom.app (L.obj r) := by
  simp only [correspondenceProjectionIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Category.id_comp]

private theorem correspondenceProjectionIso_rfl :
    correspondenceProjectionIso L (rfl : p₂ ≫ p₁ = p₂ ≫ p₁) =
      correspondenceBaseChangeIso L p₁ p₂ := by
  have h : (P[p₁,p₂,(rfl : p₂ ≫ p₁ = p₂ ≫ p₁)]) = inverseImageComp R p₁ p₂ := by
    rw [projectionInverseImageIso, inverseImageCongr_refl, Iso.trans_refl]
  rw [correspondenceProjectionIso, correspondenceBaseChangeIso, h]

variable {C₀ C₁ C₂ : Scheme.{u}}
variable {q₁ : C₁ ⟶ C₀} {q₂ : C₂ ⟶ C₁} {q : C₂ ⟶ C₀}
variable {a₀ b₀ : C₀ ⟶ X₀} {a₁ b₁ : C₁ ⟶ X₁} {a₂ b₂ : C₂ ⟶ X₂}

/-- Pulling a correspondence back twice agrees with pulling it back along any equal
composite projections, under the canonical coefficient comparison. -/
theorem correspondenceCoefficient_paste_projection
    (hp : p₂ ≫ p₁ = p) (hq : q₂ ≫ q₁ = q)
    (ha₁ : a₁ ≫ p₁ = q₁ ≫ a₀) (hb₁ : b₁ ≫ p₁ = q₁ ≫ b₀)
    (ha₂ : a₂ ≫ p₂ = q₂ ≫ a₁) (hb₂ : b₂ ≫ p₂ = q₂ ≫ b₁)
    (ha : a₂ ≫ p = q ≫ a₀) (hb : b₂ ≫ p = q ≫ b₀)
    (c : L ⋙ I[b₀] ⟶ L ⋙ I[a₀]) :
    Functor.whiskerRight (correspondenceProjectionIso L hp).hom I[b₂] ≫
        correspondenceCoefficient ha hb c =
      correspondenceCoefficient ha₂ hb₂ (correspondenceCoefficient ha₁ hb₁ c) ≫
        Functor.whiskerRight (correspondenceProjectionIso L hp).hom I[a₂] := by
  subst p
  subst q
  rw [correspondenceProjectionIso_rfl]
  exact correspondenceCoefficient_paste ha₁ hb₁ ha₂ hb₂ ha hb c

end Pasting

section Refinement

variable {X Y Z C T : Scheme.{u}}
variable (pr : Y ⟶ X) (j : T ⟶ C) (π : C ⟶ Z)

private theorem inverseImageSquare_commonComposite (g : Z ⟶ X) (l : T ⟶ Y)
    (q : T ⟶ Z) (h : l ≫ pr = q ≫ g) (M : ModuleSheaf X R) :
    (inverseImageSquare R pr g l q h).hom.app M =
      (P[pr,l,(rfl : l ≫ pr = l ≫ pr)]).hom.app M ≫
        (P[g,q,h.symm]).inv.app M := by
  apply (cancel_mono ((P[g,q,h.symm]).hom.app M)).mp
  change ((P[pr,l,h]).hom.app M ≫ (inverseImageComp R g q).inv.app M) ≫
      (P[g,q,h.symm]).hom.app M = _
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  change (P[pr,l,h]).hom.app M ≫ (inverseImageComp R g q).inv.app M ≫
      (inverseImageComp R g q).hom.app M ≫ (inverseImageCongr R h.symm).hom.app M = _
  rw [Iso.inv_hom_id_app_assoc, projectionInverseImageIso_congr_comp]

private theorem inverseImageSquare_refined_composite (g : Z ⟶ X) (l : T ⟶ Y)
    (h : l ≫ pr = j ≫ π ≫ g) (h' : l ≫ pr = (j ≫ π) ≫ g) (M : ModuleSheaf X R) :
    (inverseImageSquare R pr (π ≫ g) l j h).hom.app M ≫
      I[j].map ((inverseImageComp R g π).inv.app M) ≫
      (inverseImageComp R π j).hom.app (I[g].obj M) =
    (inverseImageSquare R pr g l (j ≫ π) h').hom.app M := by
  let e := P[g,(j ≫ π),h'.symm]
  let d := P[(π ≫ g),j,h.symm]
  have hcomp := projectionInverseImageIso_paste R g (π ≫ g) (l ≫ pr) π j (j ≫ π)
    rfl h.symm h'.symm rfl M
  have hr {X₁ X₂ X₃ : Scheme.{u}} (p₁ : X₂ ⟶ X₁) (p₂ : X₃ ⟶ X₂) :
      (P[p₁,p₂,(rfl : p₂ ≫ p₁ = p₂ ≫ p₁)]) = inverseImageComp R p₁ p₂ := by
    rw [projectionInverseImageIso, inverseImageCongr_refl, Iso.trans_refl]
  rw [hr, hr] at hcomp
  change I[j].map ((inverseImageComp R g π).hom.app M) ≫ d.hom.app M =
    (inverseImageComp R π j).hom.app (I[g].obj M) ≫ e.hom.app M at hcomp
  apply (cancel_mono (e.hom.app M)).mp
  rw [inverseImageSquare_commonComposite pr, inverseImageSquare_commonComposite pr]
  simp only [Category.assoc]
  change _ ≫ d.inv.app M ≫ I[j].map ((inverseImageComp R g π).inv.app M) ≫
      (inverseImageComp R π j).hom.app (I[g].obj M) ≫ e.hom.app M =
    _ ≫ e.inv.app M ≫ e.hom.app M
  rw [← hcomp, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    (I[j]).map_id (I[π ≫ g].obj M), Category.id_comp, Iso.inv_hom_id_app, Iso.inv_hom_id_app]

variable {a₀ b₀ : Z ⟶ X} {a b : T ⟶ Y}
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X R}

/-- Refining both legs before taking a coefficient pullback agrees with incorporating
the refinement into the composite projection of the correspondence. -/
theorem correspondenceCoefficient_refined_composite
    (ha : a ≫ pr = j ≫ π ≫ a₀) (hb : b ≫ pr = j ≫ π ≫ b₀)
    (ha' : a ≫ pr = (j ≫ π) ≫ a₀) (hb' : b ≫ pr = (j ≫ π) ≫ b₀)
    (c : L ⋙ I[b₀] ⟶ L ⋙ I[a₀]) :
    correspondenceCoefficient (pr := pr) (prC := j) ha hb (refinedCoefficient π c) =
      correspondenceCoefficient (pr := pr) (prC := j ≫ π) ha' hb' c := by
  refine NatTrans.ext (funext fun n => ?_)
  let M := L.obj n
  let A := (inverseImageSquare R pr a₀ a (j ≫ π) ha').app M
  let B := (inverseImageSquare R pr b₀ b (j ≫ π) hb').app M
  let Ar := (inverseImageSquare R pr (π ≫ a₀) a j ha).app M
  let Br := (inverseImageSquare R pr (π ≫ b₀) b j hb).app M
  let D₁ := (inverseImageComp R a₀ π).app M
  let D₂ := (inverseImageComp R b₀ π).app M
  let E := inverseImageComp R π j
  have h₁ : Ar.hom ≫ I[j].map D₁.inv ≫ E.hom.app (I[a₀].obj M) = A.hom :=
    inverseImageSquare_refined_composite pr j π a₀ a ha ha' M
  have h₂ : Br.hom ≫ I[j].map D₂.inv ≫ E.hom.app (I[b₀].obj M) = B.hom :=
    inverseImageSquare_refined_composite pr j π b₀ b hb hb' M
  have hn := E.hom.naturality (c.app n)
  change I[j].map (I[π].map (c.app n)) ≫ E.hom.app (I[a₀].obj M) =
    E.hom.app (I[b₀].obj M) ≫ I[j ≫ π].map (c.app n) at hn
  change Br.hom ≫ I[j].map (D₂.inv ≫ I[π].map (c.app n) ≫ D₁.hom) ≫ Ar.inv =
    B.hom ≫ I[j ≫ π].map (c.app n) ≫ A.inv
  apply (cancel_mono A.hom).mp
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h₁, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc (I[j]) D₁.hom D₁.inv, D₁.hom_inv_id,
    (I[j]).map_id ((I[a₀] ⋙ I[π]).obj M), Category.id_comp, hn, reassoc_of% h₂]

end Refinement

section Iso

variable {X Y S : Scheme.{u}}
variable (i : X ≅ Y)
variable {M : ModuleSheaf X R} {N : ModuleSheaf Y R}

/-- The reverse coefficient comparison for a change of base by a scheme isomorphism. -/
def inverseImageIsoCancel (κ : I[i.inv].obj M ≅ N) : I[i.hom].obj N ≅ M :=
  I[i.hom].mapIso κ.symm ≪≫ (P[i.inv,i.hom,i.hom_inv_id]).app M ≪≫
    (inverseImageId R X).app M

variable (j : S ⟶ X) {J : S ⟶ Y} (hj : j ≫ i.hom = J) (hJ : J ≫ i.inv = j)

/-- After a further inverse image, the two coefficient comparisons for a change of base
by an isomorphism compose to the triangle comparison. -/
theorem inverseImageIsoCancel_projection (κ : I[i.inv].obj M ≅ N) :
    I[j].map (inverseImageIsoCancel i κ).hom ≫
        (P[i.inv,J,hJ]).inv.app M ≫ I[J].map κ.hom =
      (P[i.hom,j,hj]).hom.app N := by
  have h := projectionInverseImageIso_paste R i.inv (𝟙 X) j i.hom j J
    i.hom_inv_id (Category.comp_id j) hJ hj M
  rw [projectionInverseImageIso_base_id R j (Category.comp_id j) rfl rfl M] at h
  simp only [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp] at h
  have hcancel := congrArg (fun t => t ≫ (P[i.inv,J,hJ]).inv.app M) h
  simp only [Category.assoc, Iso.hom_inv_id_app] at hcancel
  have hn := (P[i.hom,j,hj]).hom.naturality κ.inv
  change I[j].map (I[i.hom].map κ.inv) ≫ (P[i.hom,j,hj]).hom.app (I[i.inv].obj M) =
    (P[i.hom,j,hj]).hom.app N ≫ I[J].map κ.inv at hn
  simp only [inverseImageIsoCancel, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hcancel, reassoc_of% hn, ← Functor.map_comp, κ.inv_hom_id,
    (I[J]).map_id N, Category.comp_id]

end Iso

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
