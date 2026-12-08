import Langlands.Geometry.EtaleFrobeniusLocalNaturality
import Langlands.Shimura.PEL.HarrisKottwitzUniformizerDescent

/-! # Closed-fibre restriction of the uniformizer fixed-point sum -/

noncomputable section

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor Opposite
open Langlands.Global AdelicFunctoriality Langlands.Geometry Langlands.Shimura.Coefficients
open EtaleDerivedSections EtaleInverseImage EtaleFrobeniusCorrespondenceLefschetz

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K] {p : FinitePlace ℚ}
variable (l : FinitePlacesAbove K p) (π : CoefficientIntegers l.1)

local notation "A" => HarrisCoefficientIntegers K p
local notation "O" => CoefficientIntegers l.1
local notation "I[" f "]" => inverseImage f A
local notation "J[" f "]" => inverseImage f O
local notation "U[" M "]" => cmHarrisUniformizerReduction l π M

variable {X C X₀ C₀ Xg Cg : Scheme.{0}}
variable {i : X₀ ⟶ X} {iC : C₀ ⟶ C} {pr : Xg ⟶ X₀} {prC : Cg ⟶ C₀}
variable {a b : C ⟶ X} {a₀ b₀ : C₀ ⟶ X₀} {ag bg : Cg ⟶ Xg}
variable {Fj : Xg ⟶ Xg} {k Ω : Type} [Field k] [Finite k] [Field Ω]

/-- On the geometric fibre, compare reduction before and after the
restriction of the coefficient system to the closed fibre. -/
def cmHarrisUniformizerGeometricRestrictionIso (i : X₀ ⟶ X) (pr : Xg ⟶ X₀)
    (L : ℕᵒᵖ ⥤ ModuleSheaf X A) :
    (U[L] ⋙ J[i]) ⋙ J[pr] ≅ U[L ⋙ I[i]] ⋙ J[pr] :=
  isoWhiskerRight (cmHarrisUniformizerInverseImageIso l i π L) J[pr]

/-- Reducing the coefficient diagram before restriction to the closed fibre
gives the same fixed-point sum as reducing after that restriction. -/
theorem cmHarrisUniformizerFixedPointSum_eq_of_restriction
    (E : Type) [Field E] [Algebra O E]
    (ha : a₀ ≫ i = iC ≫ a) (hb : b₀ ≫ i = iC ≫ b)
    (hag : ag ≫ pr = prC ≫ a₀) (hbg : bg ≫ pr = prC ≫ b₀)
    (s : Xg ⟶ Spec (.of Ω)) (f₀ : X₀ ⟶ Spec (.of k)) (j : ℕ)
    (hF : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (L : ℕᵒᵖ ⥤ ModuleSheaf X A) (u : L ⋙ I[b] ⟶ L ⋙ I[a]) :
    let L₁ := U[L] ⋙ J[i]
    let L₂ := U[L ⋙ I[i]]
    let φ := frobeniusCoefficient (𝒪 := O) f₀ pr Fj j hF
    let v₁ := correspondenceCoefficient (𝒪 := O) ha hb
      (cmHarrisUniformizerCorrespondenceCoefficient l π a b u)
    let v₂ := cmHarrisUniformizerCorrespondenceCoefficient l π a₀ b₀
      (correspondenceCoefficient (𝒪 := A) ha hb u)
    fixedPointSum (𝒪 := O) E s (Fj := Fj) (S := L₁ ⋙ J[pr])
        ((Functor.associator L₁ J[pr] J[Fj]).hom ≫ whiskerLeft L₁ φ)
        (correspondenceCoefficient hag hbg v₁) =
      fixedPointSum (𝒪 := O) E s (Fj := Fj) (S := L₂ ⋙ J[pr])
        ((Functor.associator L₂ J[pr] J[Fj]).hom ≫ whiskerLeft L₂ φ)
        (correspondenceCoefficient hag hbg v₂) := by
  let e := cmHarrisUniformizerInverseImageIso l i π L
  let v₁ := correspondenceCoefficient (𝒪 := O) ha hb
    (cmHarrisUniformizerCorrespondenceCoefficient l π a b u)
  let v₂ := cmHarrisUniformizerCorrespondenceCoefficient l π a₀ b₀
    (correspondenceCoefficient (𝒪 := A) ha hb u)
  let φ := frobeniusCoefficient (𝒪 := O) f₀ pr Fj j hF
  change fixedPointSum (𝒪 := O) E s (Fj := Fj) (S := (U[L] ⋙ J[i]) ⋙ J[pr])
      ((Functor.associator _ J[pr] J[Fj]).hom ≫ whiskerLeft _ φ)
      (correspondenceCoefficient hag hbg v₁) =
    fixedPointSum (𝒪 := O) E s (Fj := Fj) (S := U[L ⋙ I[i]] ⋙ J[pr])
      ((Functor.associator _ J[pr] J[Fj]).hom ≫ whiskerLeft _ φ)
      (correspondenceCoefficient hag hbg v₂)
  apply fixedPointSum_eq_of_iso (R := O) E s (cmHarrisUniformizerGeometricRestrictionIso l π i pr L)
  · refine NatTrans.ext (funext fun n => ?_)
    simpa only [cmHarrisUniformizerGeometricRestrictionIso, NatTrans.comp_app,
      isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
      associator_hom_app, Category.id_comp, Functor.comp_map] using
      (φ.naturality (e.hom.app n))
  · refine NatTrans.ext (funext fun n => ?_)
    let bSquare := inverseImageSquare O pr b₀ bg prC hbg
    let aSquare := inverseImageSquare O pr a₀ ag prC hag
    have hbSquare := bSquare.hom.naturality (e.hom.app n)
    have haSquare := aSquare.inv.naturality (e.hom.app n)
    have hv : J[b₀].map (e.hom.app n) ≫ v₂.app n =
        v₁.app n ≫ J[a₀].map (e.hom.app n) :=
      cmHarrisUniformizerCorrespondenceCoefficient_geometric l π ha hb u n
    simp only [Functor.comp_map] at hbSquare haSquare
    change J[bg].map (J[pr].map (e.hom.app n)) ≫
        (bSquare.hom.app _ ≫ J[prC].map (v₂.app n) ≫ aSquare.inv.app _) =
      (bSquare.hom.app _ ≫ J[prC].map (v₁.app n) ≫ aSquare.inv.app _) ≫
        J[ag].map (J[pr].map (e.hom.app n))
    simp only [Category.assoc, Functor.comp_obj]
    rw [reassoc_of% hbSquare, ← J[prC].map_comp_assoc, hv, J[prC].map_comp,
      Category.assoc, haSquare]
    rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
