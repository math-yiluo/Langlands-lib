import Langlands.Endoscopy.Classification.LateCopyFactor

/-! # Splitting off a test at one finite place on the pointed copy -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
namespace Langlands.Endoscopy.Classification
universe g

/-- The away operator is fixed while the test on the variable local group changes. -/
def LatePlaceProductStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeDiscrete X) (a : D.Parts) (L : LocalGroup.{g}) (v : FinitePlace F)
    (e : L.identity.toSubgroup ≃ₜ* PlaceGroupPoints F X.G (.inr v))
    (w : AdelicGroupPoints F X.G → ℂ),
    (∀ z y, w (z * ofPlace F X.G (.inr v) y) = w z) →
    ∃ Y : (D.copyOf a).space →L[ℂ] (D.copyOf a).space,
      (∀ y x, Y (L.placeCopy D a v e y x) = L.placeCopy D a v e y (Y x)) ∧
      ∀ (f : L.IdentityTest) (t : X.D.space),
        (∀ z, t.val z = L.inside f (e.symm (atPlace F X.G (.inr v) z)) * w z) →
        ∃ A : (D.copyOf a).space →L[ℂ] (D.copyOf a).space,
          (∀ x, A x = ∫ y, L.inside f y • L.placeCopy D a v e y x ∂L.onIdentity.haar) ∧
          D.copyOp a t = A ∘L Y

end Langlands.Endoscopy.Classification
