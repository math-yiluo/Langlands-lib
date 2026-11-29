import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierWeilAssembly
import Langlands.Correspondence.Laumon.WeilRealizationTensor
import Langlands.Correspondence.Laumon.NativeCondensedWeilTensorCanonical
import Langlands.Correspondence.Laumon.FourierKernelWeilComparison

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar k ≠ ℓ)]

local instance : LocallyOfFiniteType ((fourierPlane k).left ↘ Spec (.of k)) :=
  inferInstanceAs (LocallyOfFiniteType (fourierPlane k).hom)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private abbrev fourierCondensedCoefficients (k : Type u) [Field k] [Fintype k]
    (ℓ : ℕ) [Fact ℓ.Prime] :=
  ProEtaleWeilSheaf.toCondensed k ℓ (fourierPlane k).left

private abbrev fourierCondensedFrobenius (k : Type u) [Field k] [Fintype k]
    (ℓ : ℕ) [Fact ℓ.Prime] :=
  lowerStar (Profinite.padicAlgClRingObj ℓ) (fourierPlane k).hom.geometricGaloisFrobenius.asIso.inv

local notation "E" => fourierCondensedCoefficients k ℓ
local notation "Fr" => fourierCondensedFrobenius k ℓ

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The degree-zero comparison of the Fourier kernels and the coefficient comparison of the
sheaf tensor give the derived comparison for tensoring on the product line. -/
private def fourierWeilTensorIso (ψ : AddChar k (PadicAlgCl ℓ))
    (eKernel : (geometricFiberWeilLowerStar Λ (fourierPlane k).hom).obj
        (arithmeticFourierKernelSheaf ψ) ≅ (E).obj (fourierKernel ψ).obj) :
    tensorRight (arithmeticFourierKernel k ℓ ψ) ⋙ weilRealization k ℓ (fourierPlane k) ≅
      weilRealization k ℓ (fourierPlane k) ⋙
        WeilComplex.tensorLisse (fourierKernel ψ) (isLisse_fourierKernel ψ) := by
  letI := geometricGaloisFrobeniusLowerStarMonoidal Λ (fourierPlane k).hom
  let fibre := geometricFiberWeilLowerStar Λ (fourierPlane k).hom
  let B := arithmeticFourierKernelSheaf ψ
  exact weilRealizationLisseTensorIsoOfSheafComparison (X := fourierPlane k)
    B (arithmeticFourierKernelSheaf_flat ψ) (arithmeticFourierKernel k ℓ ψ) (Iso.refl _)
    (fourierKernel ψ) (isLisse_fourierKernel ψ)
    (tensorRightCompGeometricFiberWeilLowerStarIso Λ (fourierPlane k).hom B ≪≫
      Functor.isoWhiskerLeft fibre (Endofunctor.IsoAlgebra.tensorWithIsoOfIso Fr eKernel))
    (ProEtaleWeilSheaf.tensorFunctorCompToCondensedIso k ℓ (fourierPlane k).left
      (fourierKernel ψ).obj)

/-- The Fourier comparison follows from the underived equivariant comparison of the kernels. -/
private theorem arithmeticFourierWeilComparisonOfKernel
    (hKernel : ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
      [Fact (ringChar k ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ)),
      Nonempty ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ)
        (fourierPlane k).hom).obj (arithmeticFourierKernelSheaf ψ) ≅
          (fourierCondensedCoefficients k ℓ).obj (fourierKernel ψ).obj)) :
    ArithmeticFourierWeilComparisonStatement.{u} :=
  arithmeticFourierWeilComparisonOfTensorComparison fun k _ _ ℓ _ _ ψ ↦
    ⟨fourierWeilTensorIso ψ (Classical.choice (hKernel k ℓ ψ))⟩

/-- Weil realization commutes with the arithmetic Fourier transform, shift and open extension
by zero, with the prescribed composite on the shifted zero extension. -/
theorem arithmeticFourierWeilComparison : ArithmeticFourierWeilComparisonStatement.{u} :=
  arithmeticFourierWeilComparisonOfKernel fun k _ _ ℓ _ _ ψ ↦
    arithmeticFourierKernelWeilComparison (k := k) (ℓ := ℓ) ψ

end Langlands.Henniart.Laumon
