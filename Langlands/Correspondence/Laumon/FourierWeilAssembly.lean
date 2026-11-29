import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.WeilRealizationOperations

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

local instance : QuasiCompact ((fourierPlane k).left ↘ Spec (.of k)) :=
  inferInstanceAs (QuasiCompact (fourierPlane k).hom)

local instance : IsSeparated ((fourierPlane k).left ↘ Spec (.of k)) :=
  inferInstanceAs (IsSeparated (fourierPlane k).hom)

/-- The Fourier comparison follows from compatibility of tensoring with the Fourier kernel
with Weil realization. -/
def arithmeticFourierWeilIsoOfTensorComparison (ψ : AddChar k (PadicAlgCl ℓ))
    (eTensor : tensorRight (arithmeticFourierKernel k ℓ ψ) ⋙ weilRealization k ℓ (fourierPlane k) ≅
      weilRealization k ℓ (fourierPlane k) ⋙
        WeilComplex.tensorLisse (fourierKernel ψ) (isLisse_fourierKernel ψ)) :
    boundedConstructibleArithmeticFourier k ℓ ψ ⋙ weilRealization k ℓ (fourierLine k) ≅
      weilRealization k ℓ (fourierLine k) ⋙ fourierTransform ψ := by
  rw [boundedConstructibleArithmeticFourier, fourierTransform_eq]
  let pullback := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
    (fourierFirstProjection k)
  let tensor := tensorRight (arithmeticFourierKernel k ℓ ψ)
  let pushforward := boundedConstructibleLowerShriekOfCompactification ℓ
    (f := fourierSecondProjection k) (fourierProjectionCompactification k)
  let weilTensor := WeilComplex.tensorLisse (fourierKernel ψ) (isLisse_fourierKernel ψ)
  let weilPushforward := WeilComplex.derivedLowerShriek k ℓ (affinePlane.snd k)
  let weilShift := shiftFunctor (WeilComplex k ℓ (affineLine k)) (1 : ℤ)
  haveI : IsSeparated (fourierSecondProjection k).left :=
    inferInstanceAs (IsSeparated (affinePlane.snd k))
  haveI : LocallyOfFiniteType (fourierSecondProjection k).left :=
    inferInstanceAs (LocallyOfFiniteType (affinePlane.snd k))
  haveI : QuasiCompact (fourierSecondProjection k).left :=
    inferInstanceAs (QuasiCompact (affinePlane.snd k))
  exact Functor.isoWhiskerLeft (pullback ⋙ tensor ⋙ pushforward)
      (weilRealizationShiftIso ℓ (fourierLine k) 1) ≪≫
    Functor.isoWhiskerLeft (pullback ⋙ tensor)
      (Functor.isoWhiskerRight (weilRealizationLowerShriekIso ℓ (fourierSecondProjection k)
        (fourierProjectionCompactification k)) weilShift) ≪≫
    Functor.isoWhiskerLeft pullback (Functor.isoWhiskerRight eTensor (weilPushforward ⋙ weilShift)) ≪≫
    Functor.isoWhiskerRight (weilRealizationUpperStarIso ℓ (fourierFirstProjection k))
      (weilTensor ⋙ weilPushforward ⋙ weilShift)

/-- Given the comparison for the tensor operations, the shifted open-extension comparison is
exactly the composite of the Fourier, shift and open-extension isomorphisms. -/
theorem arithmeticFourierWeilComparisonOfTensorComparison
    (hTensor : ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
      [Fact (ringChar k ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ)),
      Nonempty (tensorRight (arithmeticFourierKernel k ℓ ψ) ⋙ weilRealization k ℓ (fourierPlane k) ≅
        weilRealization k ℓ (fourierPlane k) ⋙
          WeilComplex.tensorLisse (fourierKernel ψ) (isLisse_fourierKernel ψ))) :
    ArithmeticFourierWeilComparisonStatement.{u} := by
  intro k _ _ ℓ _ _ ψ
  obtain ⟨eTensor⟩ := hTensor k ℓ ψ
  let e := arithmeticFourierWeilIsoOfTensorComparison ψ eTensor
  let s := weilRealizationShiftIso ℓ (fourierLine k) 1
  refine ⟨e, s, ?_⟩
  intro U _ _ _ j _ _
  let z := weilRealizationOpenImmersionIso ℓ j
  exact ⟨z, _, rfl⟩

end Langlands.Henniart.Laumon

