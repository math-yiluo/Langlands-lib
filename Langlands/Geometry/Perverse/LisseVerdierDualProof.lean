import Langlands.Geometry.Perverse.LisseVerdierDual
import WeilConjectures.TraceFormula.DualizingSmooth
import WeilConjectures.PoincareDuality.Biduality.Constructible

/-! # The dual of a lisse sheaf by smooth purity -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

set_option maxHeartbeats 1000000 in
theorem lisseVerdierDual : LisseVerdierDualStatement.{u} := by
  intro F _ _ ℓ _ _ X _ _ _ d _ M hM B D
  constructor
  · obtain ⟨P, hP, ⟨pair⟩⟩ := hM.exists_exactPairing_singleFunctor 0
    let n : ℤ := -(2 * d : ℤ)
    let T := ProEtale.tateTwist X.left ℓ d
    let e : (dualizingComplex ℓ X).obj ≅ (DerivedCategory.singleFunctor _ n).obj T :=
      dualizingComplexSmoothIso ℓ X d ≪≫
        ((DerivedCategory.singleFunctors (Modules ℓ X.left)).shiftIso (2 * d) n 0 (by omega)).app T
    let Q := (DerivedCategory.singleFunctor (Modules ℓ X.left) 0).obj P
    have : ExactPairing Q B.obj := pair
    let : MonoidalClosed (DerivedCategory (Modules ℓ X.left)) :=
      DerivedCategory.monoidalClosed (Modules ℓ X.left)
    refine ⟨P ⊗ T, ⟨?_⟩⟩
    exact MonoidalClosed.ihomObjIsoTensor Q B.obj (dualizingComplex ℓ X).obj ≪≫
      tensorIso (Iso.refl Q) e ≪≫ hP.singleFunctorTensorObjIso T n
  · intro A
    have := isIso_verdierBiduality ℓ (X := X) B
    exact ⟨(Iso.homCongr (Iso.refl A) (asIso (verdierBiduality ℓ (X := X) B))).trans
      ((boundedConstructibleTensorIhomAdjunction (X := X) D).homEquiv A
        (dualizingComplex ℓ X)).symm⟩

end Langlands.Geometry.Perverse
