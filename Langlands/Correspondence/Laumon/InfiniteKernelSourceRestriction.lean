import Langlands.Correspondence.Laumon.InfiniteKernelIntegralModel
import Langlands.AlgebraicGeometry.ProEtaleZeroExtensionProjection

/-!
# The kernel of the constant coefficient on `A × D'`

The extended kernel `B̄_ℚ̄ℓ` on `D × D'` is the extension by zero of `Lψ(xx')` along
`A × A' ↪ D × A' ↪ D × D'`. This composite factors as `A × A' ↪ A × D' ↪ D × D'`, so the
restriction of `B̄_ℚ̄ℓ` to the open `A × D'` (the standard chart `c` of the source projective
line over `D'`) is the extension by zero of `Lψ(xx')` along `J : A × A' ↪ A × D'`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Geometry

variable (k : Type u) [Field k]

/-- The chart `c : A × D' ↪ D × D'` is an open immersion. -/
instance isOpenImmersion_infiniteKernelSourceChart_restriction :
    IsOpenImmersion (infiniteKernelSourceChart k) :=
  inferInstanceAs (IsOpenImmersion (ProjectiveLine.affineChart (fourierDualCompletion k).left))

/-- The open immersions `A × A' ↪ D × A' ↪ D × D'` factor as `A × A' ↪ A × D' ↪ D × D'`. -/
theorem fourierKernelCharts_eq_infiniteKernelPlaneOpen_comp :
    ((fourierProjectionCompactification k).overI (f := fourierSecondProjection k)).left ≫
        (fourierCompletionChart k).left =
      infiniteKernelPlaneOpen k ≫ infiniteKernelSourceChart k := by
  calc
    _ = (fourierPlaneIsoRelativeLine k).hom ≫
        (ProjectiveLine.affineChart (fourierLine k).left ≫
          ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualChart k).left) := rfl
    _ = (fourierPlaneIsoRelativeLine k).hom ≫
        (AffineSpace.map PUnit.{u + 1} (fourierDualChart k).left ≫
          ProjectiveLine.affineChart (fourierDualCompletion k).left) :=
      congrArg (fun f : 𝔸(PUnit.{u + 1}; (fourierLine k).left) ⟶ _ =>
        (fourierPlaneIsoRelativeLine k).hom ≫ f)
        (affineTraceChart_isPullback (fourierDualChart k).left).w.symm
    _ = _ := (Category.assoc _ _ _).symm

end Geometry

section Kernel

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- **The kernel of the constant coefficient on `A × D'`**: the restriction of `B̄_ℚ̄ℓ` along
the chart `c : A × D' ↪ D × D'` is the extension by zero of `Lψ(xx')` along
`J : A × A' ↪ A × D'`. -/
def infiniteKernelSourceRestrictionIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    L((infiniteKernelSourceChart k)^*⟦Λ⟧).obj ((extendedFourierKernel k ℓ ψ).obj (𝟙_ _)).obj ≅
      (D((infiniteKernelPlaneOpen k)_!open⟦Λ⟧)).obj (arithmeticFourierKernel k ℓ ψ).obj :=
  L((infiniteKernelSourceChart k)^*⟦Λ⟧).mapIso
      ((D(((fourierCompletionChart k).left)_!open⟦Λ⟧)).mapIso
        ((D((((fourierProjectionCompactification k).overI
          (f := fourierSecondProjection k)).left)_!open⟦Λ⟧)).mapIso
          (whiskerRightIso (Functor.Monoidal.εIso
            L(((fourierFirstProjection k).left)^*⟦Λ⟧)).symm _ ≪≫ λ_ _))) ≪≫
    Langlands.ProEtale.leftDerivedUpperStarOpenImmersionLowerShriekTwoIso Λ
      (fourierKernelCharts_eq_infiniteKernelPlaneOpen_comp k) _

end Kernel

end Langlands.Henniart.Laumon
