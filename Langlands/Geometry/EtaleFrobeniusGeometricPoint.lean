import Batteries.Tactic.OpenPrivate
import Langlands.Geometry.EtaleFrobeniusFieldAction

/-! # The point operator of a Frobenius lift from a finite-field model -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open private modelFrobeniusPower_eq_iterate from Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open EtaleDerivedSections EtaleInverseImage EtaleAbsoluteFrobenius

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]
variable {X₀ X : Scheme.{u}} {Ω : Type u} [Field Ω]

local notation "I[" f "]" => inverseImage f R
local notation "Z" => Spec (CommRingCat.of Ω)
local notation "Q" => sections (Spec (CommRingCat.of Ω)) R

private theorem identityLegSquare (pr : X ⟶ X₀) : 𝟙 X ≫ pr = pr ≫ 𝟙 X₀ := by simp

/-- Identify the diagram in the local operator of the identity correspondence
with sections of the model coefficients pulled back along the projected point. -/
def geometricPointSectionsIso (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R)
    (pr : X ⟶ X₀) (y : Z ⟶ X) :
    (((L ⋙ I[pr]) ⋙ I[𝟙 X]) ⋙ I[y]) ⋙ Q ≅ (L ⋙ I[y ≫ pr]) ⋙ Q :=
  localOperatorBaseChangeIso (S := L) (Iso.refl Z) (identityLegSquare pr)
      ((Category.id_comp (y ≫ pr)).symm) ≪≫
    identityLocalSectionsIso L (y ≫ pr)

variable {k : Type u} [Field k] [Finite k]
variable (f₀ : X₀ ⟶ Spec (.of k)) (pr : X ⟶ X₀) (F : X ⟶ X) (j : ℕ)
variable (hF : F ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))

local notation "p" => ringChar k
local notation "hp" => FiniteField.ringChar_prime k
local notation "n" => FiniteField.frobeniusExponent k * j
local notation "h₀" => Scheme.isOfCharacteristic_of_hom_spec f₀
local notation "A" => X₀.iterateFrobenius hp h₀ n

private theorem frobeniusCoefficient_eq_pullback (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) :
    (Functor.associator L I[pr] I[F]).hom ≫ whiskerLeft L
      (frobeniusCoefficient (𝒪 := R) f₀ pr F j hF) =
    frobeniusCoefficientPullback
      (hF.trans (congrArg (fun t => pr ≫ t) (modelFrobeniusPower_eq_iterate f₀ j)))
      (whiskerLeft L (inverseImageFrobeniusIso hp h₀ n R).hom ≫ L.rightUnitor.hom) := by
  refine NatTrans.ext (funext fun m => ?_)
  simp only [frobeniusCoefficient, frobeniusCoefficientPullback, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, associator_hom_app, leftUnitor_hom_app,
    rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj, Category.id_comp,
    Category.comp_id]

/-- The operator of a Frobenius lift on the local section diagram is identified
with pullback along inverse Frobenius on the point field. -/
theorem localOperator_frobeniusCoefficient_eq_pointSectionsPullback
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) (y : Z ⟶ X)
    (hy : y ≫ 𝟙 X = (y ≫ 𝟙 X) ≫ F) (hZ : (p : Γ(Z, ⊤)) = 0)
    (g : Z ⟶ Z) (hg : g ≫ (y ≫ pr) = y ≫ pr)
    (hgF : (Z).iterateFrobenius hp hZ n ≫ g = 𝟙 Z) :
    localOperator ((Functor.associator L I[pr] I[F]).hom ≫ whiskerLeft L
        (frobeniusCoefficient f₀ pr F j hF)) (𝟙 _) y hy ≫
      (geometricPointSectionsIso L pr y).hom =
    (geometricPointSectionsIso L pr y).hom ≫ pointSectionsPullback L (y ≫ pr) g hg := by
  let x := y ≫ pr
  let hFA : F ≫ pr = pr ≫ A :=
    hF.trans (congrArg (fun t => pr ≫ t) (modelFrobeniusPower_eq_iterate f₀ j))
  have hx : x = x ≫ A := by
    simpa only [Category.comp_id, Category.assoc, hFA, x] using
      congrArg (fun t => t ≫ pr) hy
  have hx' : x ≫ 𝟙 X₀ = (x ≫ 𝟙 X₀) ≫ A := by simpa only [Category.comp_id] using hx
  let φ := whiskerLeft L (inverseImageFrobeniusIso hp h₀ n R).hom ≫ L.rightUnitor.hom
  have h₁ := identityLocalOperator_baseChange (Iso.refl Z) hFA
    (Category.id_comp x).symm hx' hy (identityLegSquare pr) φ
  have h₂ := localOperator_identity_eq_pointFrobeniusOperator φ x hx hx'
  have h₃ := pointFrobeniusOperator_eq_inverseFrobenius L hp h₀ hZ n x hx g hg hgF
  rw [frobeniusCoefficient_eq_pullback f₀ pr F j hF L]
  simp only [geometricPointSectionsIso, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% h₁, h₂, show pointFrobeniusOperator φ x hx = _ from h₃]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
