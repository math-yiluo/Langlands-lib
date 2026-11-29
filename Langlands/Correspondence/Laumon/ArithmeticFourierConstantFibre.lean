import Langlands.Correspondence.Laumon.ArithmeticAffineLineCohomology
import Langlands.Correspondence.Laumon.ArithmeticFourierOriginFibre

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l
variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The arithmetic fibre at zero of the Fourier transform of the unit is `E(-1)[-1]`. -/
theorem arithmeticFourier_constant_originFibre (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ (fourierOrigin k)).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (𝟙_ _)) ≅
        boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-1)) := by
  let T := boundedConstructibleTateTwist ℓ (fourierBase k) (-1) 0
  exact ⟨arithmeticFourierOriginFibreIso k ℓ ψ (𝟙_ _) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso
      (arithmeticAffineLineLowerShriekUnitIso k ℓ ≪≫
        boundedConstructibleTateTwistShiftIso ℓ (fourierBase k) (-1) (-2)) ≪≫
    (shiftFunctorAdd' _ (-2 : ℤ) 1 (-1) (by decide)).symm.app T ≪≫
    (boundedConstructibleTateTwistShiftIso ℓ (fourierBase k) (-1) (-1)).symm⟩

end Langlands.Henniart.Laumon
