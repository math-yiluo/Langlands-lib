import Batteries.Tactic.OpenPrivate
import Langlands.Geometry.EtaleFrobeniusBetweenPoints
import Langlands.Geometry.EtaleFrobeniusGeometricPoint

/-! # The point operator of a Frobenius lift on a model correspondence -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open private modelFrobeniusPower_eq_iterate from Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open private frobeniusCoefficient_eq_pullback from Langlands.Geometry.EtaleFrobeniusGeometricPoint

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage EtaleAbsoluteFrobenius

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {R : Type u} [CommRing R] {X₀ X C₀ C : Scheme.{u}} {Ω : Type u} [Field Ω]

local notation "I[" f "]" => inverseImage f R
local notation "Z" => Spec (CommRingCat.of Ω)
local notation "Q" => sections (Spec (CommRingCat.of Ω)) R

variable {pr : X ⟶ X₀} {prC : C ⟶ C₀}
variable {a b : C₀ ⟶ X₀} {a' b' : C ⟶ X}

/-- Identify the local section diagram on the pulled-back correspondence with
sections of the model coefficients along its projected first-leg point. -/
def geometricCorrespondencePointSectionsIso (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R)
    (ha : a' ≫ pr = prC ≫ a) (y : Z ⟶ C) :
    ((((L ⋙ I[pr]) ⋙ I[a']) ⋙ I[y]) ⋙ Q) ≅
      (L ⋙ I[(y ≫ prC) ≫ a]) ⋙ Q :=
  localOperatorBaseChangeIso (S := L) (Iso.refl Z) ha (Category.id_comp (y ≫ prC)).symm ≪≫
    modelPointSectionsIso L a (y ≫ prC) rfl

variable {k : Type u} [Field k] [Finite k]
variable (f₀ : X₀ ⟶ Spec (.of k)) {F : X ⟶ X} (j : ℕ)
variable (hF : F ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))

local notation "p" => ringChar k
local notation "hp" => FiniteField.ringChar_prime k
local notation "n" => FiniteField.frobeniusExponent k * j
local notation "h₀" => Scheme.isOfCharacteristic_of_hom_spec f₀
local notation "A" => X₀.iterateFrobenius hp h₀ n

/-- The local operator for a Frobenius lift pulls sections back along
inverse Frobenius between the two leg points and then applies the model
correspondence coefficient. -/
theorem localOperator_frobeniusCoefficient_eq_inversePullback_app
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) (u : L ⋙ I[b] ⟶ L ⋙ I[a])
    (ha : a' ≫ pr = prC ≫ a) (hb : b' ≫ pr = prC ≫ b)
    (y : Z ⟶ C) (hy : y ≫ a' = (y ≫ b') ≫ F) (hZ : (p : Γ(Z, ⊤)) = 0)
    (g : Z ⟶ Z) (hg : g ≫ ((y ≫ prC) ≫ a) = (y ≫ prC) ≫ b)
    (hgF : (Z).iterateFrobenius hp hZ n ≫ g = 𝟙 Z) (i : ℕᵒᵖ) :
    (localOperator ((Functor.associator L I[pr] I[F]).hom ≫ whiskerLeft L
        (frobeniusCoefficient f₀ pr F j hF)) (correspondenceCoefficient ha hb u) y hy).app i ≫
      (geometricCorrespondencePointSectionsIso L ha y).hom.app i =
    (geometricCorrespondencePointSectionsIso L ha y).hom.app i ≫
      sectionsPullbackWithCoefficients g R
        ((projectionInverseImageIso R ((y ≫ prC) ≫ a) ((y ≫ prC) ≫ b) g hg).hom.app
          (L.obj i)) ≫ (correspondencePointSectionsMap u (y ≫ prC)).app i := by
  let z := y ≫ prC
  let hFA : F ≫ pr = pr ≫ A :=
    hF.trans (congrArg (fun t => pr ≫ t) (modelFrobeniusPower_eq_iterate f₀ j))
  have hz : z ≫ a = (z ≫ b) ≫ A := by
    have h := congrArg (· ≫ pr) hy
    simpa only [Category.assoc, hFA, ha, reassoc_of% hb, z] using
      (show (y ≫ a') ≫ pr = ((y ≫ b') ≫ F) ≫ pr from h)
  let φ := whiskerLeft L (inverseImageFrobeniusIso hp h₀ n R).hom ≫ L.rightUnitor.hom
  have hbase := localOperator_baseChange (Iso.refl Z) ha hb hFA
    (Category.id_comp z).symm hz hy φ u
  have hbase_app := congrArg (fun t => t.app i) hbase
  have hlocal := localOperator_iterateFrobenius_eq_inversePullback_app hp h₀ hZ n u z hz g hg hgF i
  rw [frobeniusCoefficient_eq_pullback f₀ pr F j hF L]
  simp only [geometricCorrespondencePointSectionsIso, Iso.trans_hom, NatTrans.comp_app]
  simp only [NatTrans.comp_app] at hbase_app
  rw [reassoc_of% hbase_app]
  erw [hlocal]
  exact (Category.assoc _ _ _).symm

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
