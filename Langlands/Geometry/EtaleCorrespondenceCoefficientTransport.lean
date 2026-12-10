import Langlands.Geometry.EtaleCorrespondenceProjectionPasting

/-! # Transport of a correspondence along an isomorphism of coefficient systems -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry _root_.CategoryTheory
open EtaleDerivedSections EtaleInverseImage EtaleCorrespondenceCoefficientRefinement

set_option autoImplicit false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

variable {R : Type u} [CommRing R]

local notation "I[" f "]" => inverseImage f R

section Systems

variable {X Y : Scheme.{u}} {a b : Y ⟶ X}
variable {L M : ℕᵒᵖ ⥤ ModuleSheaf X R}

/-- Express the coefficient of a correspondence on an isomorphic system. -/
def transportCorrespondenceCoefficient (e : L ≅ M) (c : L ⋙ I[b] ⟶ L ⋙ I[a]) :
    M ⋙ I[b] ⟶ M ⋙ I[a] :=
  Functor.whiskerRight e.inv I[b] ≫ c ≫ Functor.whiskerRight e.hom I[a]

@[reassoc]
theorem transportCorrespondenceCoefficient_comp (e : L ≅ M)
    (c : L ⋙ I[b] ⟶ L ⋙ I[a]) :
    Functor.whiskerRight e.hom I[b] ≫ transportCorrespondenceCoefficient e c =
      c ≫ Functor.whiskerRight e.hom I[a] := by
  refine NatTrans.ext (funext fun n => ?_)
  simp only [transportCorrespondenceCoefficient, NatTrans.comp_app,
    Functor.whiskerRight_app, ← (I[b]).map_comp_assoc,
    Iso.hom_inv_id_app, (I[b]).map_id, Category.id_comp]

variable {X' Y' : Scheme.{u}} {p : X' ⟶ X} {q : Y' ⟶ Y} {a' b' : Y' ⟶ X'}
variable (ha : a' ≫ p = q ≫ a) (hb : b' ≫ p = q ≫ b)

/-- Pulling back a coefficient along the squares of a correspondence preserves an
intertwining identity on the coefficient systems. -/
theorem correspondenceCoefficient_intertwine
    (e : L ⟶ M) (c : L ⋙ I[b] ⟶ L ⋙ I[a]) (d : M ⋙ I[b] ⟶ M ⋙ I[a])
    (h : Functor.whiskerRight e I[b] ≫ d = c ≫ Functor.whiskerRight e I[a]) :
    Functor.whiskerRight (Functor.whiskerRight e I[p]) I[b'] ≫ correspondenceCoefficient ha hb d =
      correspondenceCoefficient ha hb c ≫ Functor.whiskerRight (Functor.whiskerRight e I[p]) I[a'] := by
  refine NatTrans.ext (funext fun n => ?_)
  let A := inverseImageSquare R p a a' q ha
  let B := inverseImageSquare R p b b' q hb
  have hn := congrArg (fun t => t.app n) h
  have hB := B.hom.naturality (e.app n)
  have hA := A.inv.naturality (e.app n)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.comp_map] at hn hA hB
  change I[b'].map (I[p].map (e.app n)) ≫
      (B.hom.app _ ≫ I[q].map (d.app n) ≫ A.inv.app _) =
    (B.hom.app _ ≫ I[q].map (c.app n) ≫ A.inv.app _) ≫ I[a'].map (I[p].map (e.app n))
  simp only [Category.assoc, Functor.comp_obj]
  rw [reassoc_of% hB, ← I[q].map_comp_assoc, hn, I[q].map_comp, Category.assoc, hA]

end Systems

section Legs

variable {X Y Z C T : Scheme.{u}} {pr : Y ⟶ X}
variable {a₀ b₀ : Z ⟶ X} {π : C ⟶ Z} {j : T ⟶ C}
variable {a₁ b₁ : C ⟶ X} {a b : T ⟶ Y}
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X R}

/-- The refinement formula also applies when the composite legs are expressed
using equal morphisms. -/
theorem correspondenceCoefficient_refined_composite_of_legs
    (h₁ : π ≫ a₀ = a₁) (h₂ : π ≫ b₀ = b₁)
    (ha : a ≫ pr = j ≫ a₁) (hb : b ≫ pr = j ≫ b₁)
    (ha' : a ≫ pr = (j ≫ π) ≫ a₀) (hb' : b ≫ pr = (j ≫ π) ≫ b₀)
    (c : L ⋙ I[b₀] ⟶ L ⋙ I[a₀]) :
    correspondenceCoefficient (pr := pr) (prC := j) ha hb
        (Functor.whiskerLeft L (inverseImageCongr R h₂).inv ≫ refinedCoefficient π c ≫
          Functor.whiskerLeft L (inverseImageCongr R h₁).hom) =
      correspondenceCoefficient (pr := pr) (prC := j ≫ π) ha' hb' c := by
  subst a₁
  subst b₁
  simpa only [inverseImageCongr_refl, Iso.refl_hom, Iso.refl_inv, Functor.whiskerLeft_id',
    Category.id_comp, Category.comp_id] using
    (correspondenceCoefficient_refined_composite (pr := pr) (j := j) (π := π) ha hb ha' hb' c)

end Legs

section Iso

variable {X Y : Scheme.{u}} (i : X ≅ Y)
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X R} {M : ℕᵒᵖ ⥤ ModuleSheaf Y R}

/-- Transport a diagram of coefficient sheaves back across the isomorphism of
schemes. -/
def correspondenceInverseImageIsoCancel (κ : L ⋙ I[i.inv] ≅ M) : M ⋙ I[i.hom] ≅ L :=
  Functor.isoWhiskerRight κ.symm I[i.hom] ≪≫
    correspondenceProjectionIso L i.hom_inv_id ≪≫
    Functor.isoWhiskerLeft L (inverseImageId R X) ≪≫ L.rightUnitor

@[simp]
theorem correspondenceInverseImageIsoCancel_hom_app (κ : L ⋙ I[i.inv] ≅ M) (r : ℕᵒᵖ) :
    (correspondenceInverseImageIsoCancel i κ).hom.app r =
      (inverseImageIsoCancel i (κ.app r)).hom := by
  simp only [correspondenceInverseImageIsoCancel, inverseImageIsoCancel, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerRight_hom, Iso.symm_hom, Functor.whiskerRight_app,
    correspondenceProjectionIso_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom]
  erw [Category.comp_id ((inverseImageId R X).hom.app (L.obj r))]

end Iso

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
