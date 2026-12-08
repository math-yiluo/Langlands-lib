import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

/-! # Pasting the coefficient squares of a Frobenius correspondence -/

noncomputable section

universe u wX wC wR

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

private theorem inverseImageCongr_symm {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    (inverseImageCongr R h).symm = inverseImageCongr R h.symm := by
  subst g
  simp only [inverseImageCongr_refl, Iso.refl_symm]

private theorem inverseImageSquare_flip {X Y X' Y' : Scheme.{u}}
    (f : Y ⟶ X) (i : X' ⟶ X) (j : Y' ⟶ Y) (g : Y' ⟶ X') (h : j ≫ f = g ≫ i) :
    (inverseImageSquare R f i j g h).symm = inverseImageSquare R i f g j h.symm := by
  apply Iso.ext
  simp only [inverseImageSquare, projectionInverseImageIso, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_inv, Category.assoc]
  have hc := congrArg Iso.hom (inverseImageCongr_symm (R := R) h)
  exact congrArg (fun t => (inverseImageComp R i g).hom ≫ t ≫
    (inverseImageComp R f j).inv) hc

/-- The comparison between two successive coefficient pullbacks and pullback along their composite. -/
def correspondenceBaseChangeIso {X₀ X₁ X₂ : Scheme.{u}}
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) (p₁ : X₁ ⟶ X₀) (p₂ : X₂ ⟶ X₁) :
    (L ⋙ I[p₁]) ⋙ I[p₂] ≅ L ⋙ I[p₂ ≫ p₁] :=
  Functor.associator L I[p₁] I[p₂] ≪≫ Functor.isoWhiskerLeft L (inverseImageComp R p₁ p₂)

/-- The geometric coefficient map resulting from two successive base changes
agrees with that for the pasted square under the coefficient comparison. -/
theorem correspondenceCoefficient_paste {X₀ X₁ X₂ C₀ C₁ C₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ X₀} {p₂ : X₂ ⟶ X₁} {q₁ : C₁ ⟶ C₀} {q₂ : C₂ ⟶ C₁}
    {a₀ b₀ : C₀ ⟶ X₀} {a₁ b₁ : C₁ ⟶ X₁} {a₂ b₂ : C₂ ⟶ X₂}
    (ha₁ : a₁ ≫ p₁ = q₁ ≫ a₀) (hb₁ : b₁ ≫ p₁ = q₁ ≫ b₀)
    (ha₂ : a₂ ≫ p₂ = q₂ ≫ a₁) (hb₂ : b₂ ≫ p₂ = q₂ ≫ b₁)
    (ha : a₂ ≫ p₂ ≫ p₁ = (q₂ ≫ q₁) ≫ a₀) (hb : b₂ ≫ p₂ ≫ p₁ = (q₂ ≫ q₁) ≫ b₀)
    {L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R} (c : L ⋙ I[b₀] ⟶ L ⋙ I[a₀]) :
    Functor.whiskerRight (correspondenceBaseChangeIso L p₁ p₂).hom I[b₂] ≫
        correspondenceCoefficient ha hb c =
      correspondenceCoefficient ha₂ hb₂ (correspondenceCoefficient ha₁ hb₁ c) ≫
        Functor.whiskerRight (correspondenceBaseChangeIso L p₁ p₂).hom I[a₂] := by
  refine NatTrans.ext (funext fun n => ?_)
  let F := L.obj n
  let E := (inverseImageComp R p₁ p₂).app F
  let A₁ := (inverseImageSquare R p₁ a₀ a₁ q₁ ha₁).app F
  let B₁ := (inverseImageSquare R p₁ b₀ b₁ q₁ hb₁).app F
  let A₂ := (inverseImageSquare R p₂ a₁ a₂ q₂ ha₂).app (I[p₁].obj F)
  let B₂ := (inverseImageSquare R p₂ b₁ b₂ q₂ hb₂).app (I[p₁].obj F)
  let A := (inverseImageSquare R (p₂ ≫ p₁) a₀ a₂ (q₂ ≫ q₁) ha).app F
  let B := (inverseImageSquare R (p₂ ≫ p₁) b₀ b₂ (q₂ ≫ q₁) hb).app F
  let D := inverseImageComp R q₁ q₂
  have pasteA : I[q₂].map A₁.inv ≫ A₂.inv ≫ I[a₂].map E.hom =
      D.hom.app (I[a₀].obj F) ≫ A.inv := by
    have h := inverseImageSquare_comp R a₀ p₁ q₁ a₁ ha₁.symm p₂ q₂ a₂ ha₂.symm ha.symm F
    rw [← inverseImageSquare_flip p₁ a₀ a₁ q₁ ha₁, ← inverseImageSquare_flip p₂ a₁ a₂ q₂ ha₂,
      ← inverseImageSquare_flip (p₂ ≫ p₁) a₀ a₂ (q₂ ≫ q₁) ha] at h
    exact h
  have pasteB : I[q₂].map B₁.inv ≫ B₂.inv ≫ I[b₂].map E.hom =
      D.hom.app (I[b₀].obj F) ≫ B.inv := by
    have h := inverseImageSquare_comp R b₀ p₁ q₁ b₁ hb₁.symm p₂ q₂ b₂ hb₂.symm hb.symm F
    rw [← inverseImageSquare_flip p₁ b₀ b₁ q₁ hb₁, ← inverseImageSquare_flip p₂ b₁ b₂ q₂ hb₂,
      ← inverseImageSquare_flip (p₂ ≫ p₁) b₀ b₂ (q₂ ≫ q₁) hb] at h
    exact h
  simp only [correspondenceBaseChangeIso, correspondenceCoefficient, NatTrans.comp_app,
    Iso.trans_hom, Functor.isoWhiskerLeft_hom, associator_hom_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp]
  change I[b₂].map E.hom ≫ (B.hom ≫ I[q₂ ≫ q₁].map (c.app n) ≫ A.inv) =
    (B₂.hom ≫ I[q₂].map (B₁.hom ≫ I[q₁].map (c.app n) ≫ A₁.inv) ≫ A₂.inv) ≫ I[a₂].map E.hom
  apply (cancel_epi (I[q₂].map B₁.inv ≫ B₂.inv)).mp
  simp only [Category.assoc, Functor.map_comp, Iso.inv_hom_id_assoc]
  rw [← (I[q₂]).map_comp_assoc, B₁.inv_hom_id, (I[q₂]).map_id, Category.id_comp,
    reassoc_of% pasteB, B.inv_hom_id_assoc, pasteA]
  exact (D.hom.naturality_assoc (c.app n) A.inv).symm

section Global

variable {X : Scheme.{u}} {Γ : Type u} [Group Γ] [Fintype Γ]
variable (P : Action X.Etale Γ) (hP : IsFiniteGeometricTorsor X P)
variable [HasDerivedCategory.{wX} (ModuleSheaf X R)]
variable [HasDerivedCategory.{wC} (ModuleSheaf P.V.left R)]
variable [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
variable {c : P.V.left ⟶ X} {J : X ⟶ X}
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X R} {M : ℕᵒᵖ ⥤ ModuleSheaf P.V.left R}

/-- The global operator for a composite coefficient map uses the pullback with the
forward map followed by the trace with the reverse map. -/
theorem globalOperator_factor_app (i : ℕ) (k : ℕᵒᵖ)
    (φ : L ⋙ I[J] ⟶ L) (a : L ⋙ I[c] ⟶ M) (b : M ⟶ L ⋙ I[P.V.hom]) :
    (globalOperator P hP i φ (a ≫ b)).app k =
      cohomologyPullbackWithCoefficients J R i (φ.app k) ≫
        cohomologyPullbackWithCoefficients c R i (a.app k) ≫
        stageTrace P R hP i rfl (L.obj k) (b.app k) := by
  rw [globalOperator_app]
  simp only [NatTrans.comp_app, cohomologyPullbackWithCoefficients, stageTrace,
    inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp, Category.assoc, Category.id_comp]

end Global

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
