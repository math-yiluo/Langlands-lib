import Langlands.Geometry.EtaleAbsoluteFrobeniusNaturality
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Geometry.EtaleInverseImageScalarSquare

/-! # Scalar extension of the Frobenius coefficient map -/

noncomputable section

universe u

namespace Langlands.Geometry

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor
open EtaleAbsoluteFrobenius EtaleDerivedSections EtaleInverseImage EtaleDirectImage EtaleCohomologyAction
open EtaleFrobeniusCorrespondenceLefschetz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
variable {X : Scheme.{u}}

local notation "E[" Z "]" => sheafExtendScalars φ Z
local notation "I[" f "]" => inverseImage f R
local notation "J[" f "]" => inverseImage f S
local notation "e[" f "]" => inverseImageExtendScalarsIso φ f

section Absolute

variable {p : ℕ} (hp : p.Prime) (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ)
local notation "a" => X.iterateFrobenius hp hX n

private theorem conjugate_absolute (T : Type u) [CommRing T] :
    conjugateEquiv Adjunction.id (inverseImageAdjunction a T)
      (inverseImageFrobeniusIso hp hX n T).hom =
        (directImageIterateFrobeniusIso hp n T hX).inv := by
  exact congrArg Iso.hom
    (Equiv.apply_symm_apply (conjugateIsoEquiv Adjunction.id (inverseImageAdjunction a T))
      (directImageIterateFrobeniusIso hp n T hX).symm)

/-- Scalar extension commutes with the canonical absolute Frobenius identification. -/
theorem inverseImageExtendScalarsIso_frobenius :
    e[a].hom ≫ whiskerRight (inverseImageFrobeniusIso hp hX n R).hom E[X] ≫
        E[X].leftUnitor.hom =
      whiskerLeft E[X] (inverseImageFrobeniusIso hp hX n S).hom ≫
        E[X].rightUnitor.hom := by
  apply (conjugateEquiv (sheafExtendRestrictScalarsAdj φ X)
    ((sheafExtendRestrictScalarsAdj φ X).comp (inverseImageAdjunction a S))).injective
  rw [← conjugateEquiv_comp _
      ((inverseImageAdjunction a R).comp (sheafExtendRestrictScalarsAdj φ X)),
    ← conjugateEquiv_comp _ (Adjunction.id.comp (sheafExtendRestrictScalarsAdj φ X)),
    ← conjugateEquiv_comp _ ((sheafExtendRestrictScalarsAdj φ X).comp Adjunction.id)]
  simp only [conjugate_inverseImageExtendScalarsIso, conjugateEquiv_whiskerRight,
    conjugateEquiv_whiskerLeft, conjugate_absolute, conjugateEquiv_leftUnitor_hom,
    conjugateEquiv_rightUnitor_hom]
  apply NatTrans.ext
  funext G
  dsimp [directImageRestrictScalarsIso]
  simp only [Category.id_comp]
  apply Sheaf.hom_ext
  rfl

end Absolute

/-- Scalar extension commutes with the Frobenius coefficient map pulled back
from a scheme over a finite field. -/
@[reassoc]
theorem frobeniusCoefficient_extendScalars
    {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}}
    (f₀ : X₀ ⟶ Spec (.of k)) (pr : X ⟶ X₀) (Fj : X ⟶ X) (j : ℕ)
    (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (G : ModuleSheaf X₀ R) :
    J[Fj].map (e[pr].hom.app G) ≫ e[Fj].hom.app (I[pr].obj G) ≫
        E[X].map ((frobeniusCoefficient f₀ pr Fj j hFj).app G) =
      (frobeniusCoefficient f₀ pr Fj j hFj).app (E[X₀].obj G) ≫ e[pr].hom.app G := by
  let hp := FiniteField.ringChar_prime k
  let hX₀ : (ringChar k : Γ(X₀, ⊤)) = 0 := Scheme.isOfCharacteristic_of_hom_spec f₀
  let n := FiniteField.frobeniusExponent k * j
  let a := X₀.iterateFrobenius hp hX₀ n
  let α : I[a].obj G ⟶ G := (inverseImageFrobeniusIso hp hX₀ n R).hom.app G
  let β : J[a].obj (E[X₀].obj G) ⟶ E[X₀].obj G :=
    (inverseImageFrobeniusIso hp hX₀ n S).hom.app (E[X₀].obj G)
  have hα : e[a].hom.app G ≫ E[X₀].map α = β := by
    have h := congrArg (fun t => t.app G) (inverseImageExtendScalarsIso_frobenius φ hp hX₀ n)
    change e[a].hom.app G ≫ E[X₀].map α ≫ 𝟙 (E[X₀].obj G) =
      β ≫ 𝟙 (E[X₀].obj G) at h
    rw [Category.comp_id, Category.comp_id] at h
    exact h
  simp only [frobeniusCoefficient, NatTrans.comp_app, whiskerRight_app, leftUnitor_hom_app,
    Functor.map_comp, Category.assoc]
  rw [inverseImageExtendScalarsIso_square_assoc]
  congr 1
  change J[pr].map (e[a].hom.app G) ≫ e[pr].hom.app (I[a].obj G) ≫
      E[X].map (I[pr].map α) ≫ E[X].map (𝟙 (I[pr].obj G)) =
    J[pr].map β ≫ 𝟙 (J[pr].obj (E[X₀].obj G)) ≫ e[pr].hom.app G
  have hn : J[pr].map (E[X₀].map α) ≫ e[pr].hom.app G =
      e[pr].hom.app (I[a].obj G) ≫ E[X].map (I[pr].map α) := e[pr].hom.naturality α
  rw [(E[X]).map_id, Category.comp_id, Category.id_comp, ← hn, ← (J[pr]).map_comp_assoc, hα]

end Langlands.Geometry
