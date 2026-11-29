import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRealization
import WeilConjectures.AlgebraicGeometry.IntegralResidueTensorPresentation
import WeilConjectures.AlgebraicGeometry.FourierKernelLisse

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}}

/-- Derived tensor with the complex of a flat module in degree zero is exact tensor applied
degreewise. -/
def derivedTensorRightSingleIso
    (B : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (hB : ObjectProperty.flat B) :
    letI : PreservesFiniteLimits (tensorRight B) := hB.tensorRight.preservesFiniteLimits
    tensorRight ((DerivedCategory.singleFunctor _ 0).obj B) ≅
      (tensorRight B).mapDerivedCategory := by
  haveI : PreservesFiniteLimits (tensorLeft B) := hB.1.preservesFiniteLimits
  haveI : PreservesFiniteLimits (tensorRight B) := hB.tensorRight.preservesFiniteLimits
  letI := derivedTensorPresentationBraiding (C := Mod
    (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
  exact (BraidedCategory.tensorLeftIsoTensorRight _).symm ≪≫
    (derivedTensorSingleIso B).symm ≪≫ (tensorLeft B).leftDerivedFunctorIsoMapDerivedCategory ≪≫
    Functor.mapDerivedCategoryNatIso (BraidedCategory.tensorLeftIsoTensorRight B)

section FourierKernel

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar k ≠ ℓ)]

/-- The arithmetic Fourier kernel before placement in degree zero. -/
abbrev arithmeticFourierKernelSheaf (ψ : AddChar k (PadicAlgCl ℓ)) :=
  letI : (pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k))).Over
      (Spec (.of k)) :=
    ⟨pullback.fst _ _ ≫ affineLine k ↘ Spec (.of k)⟩
  condensedFourierKernel (Profinite.padicAlgClRingObj ℓ) k (affineLine k ↘ Spec (.of k))
    (affineLine k ↘ Spec (.of k)) (condensedFourierCharacter k ℓ ψ)
    (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)))

omit [Fact (ringChar k ≠ ℓ)] in
/-- The arithmetic Fourier kernel is a flat sheaf, since the inverse character
gives its tensor inverse. -/
theorem arithmeticFourierKernelSheaf_flat (ψ : AddChar k (PadicAlgCl ℓ)) :
    ObjectProperty.flat (arithmeticFourierKernelSheaf ψ) := by
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  have hcard : IsUnit (Fintype.card k : MonObj.Γ Λ) := by
    have hn : (Fintype.card k : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simpa using (isUnit_iff_ne_zero.2 hn).map (Profinite.PadicAlgCl.constRingHom.{u} ℓ)
  have hΛ : CondensedRing.IsAdmissibleCoefficient Λ :=
    ⟨ℓ, inferInstance, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Iso.refl _⟩))))⟩
  let : (pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k))).Over
      (Spec (.of k)) :=
    ⟨pullback.fst _ _ ≫ affineLine k ↘ Spec (.of k)⟩
  let χ := condensedFourierCharacter k ℓ ψ
  obtain ⟨e⟩ := (Etale.prop_kernel_lisse.2.2.2 Λ k hcard hΛ _
    χ χ (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)))).2.2.2.1
  exact ObjectProperty.flat_of_tensorIso e

/-- The bounded constructible tensor operation used by the arithmetic Fourier transform,
after inclusion, is the derived functor of tensoring with the kernel sheaf. -/
def arithmeticFourierKernelTensorIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    letI : PreservesFiniteLimits (tensorRight (arithmeticFourierKernelSheaf ψ)) :=
      (arithmeticFourierKernelSheaf_flat ψ).tensorRight.preservesFiniteLimits
    tensorRight (arithmeticFourierKernel k ℓ ψ) ⋙ (boundedConstructible _).ι ≅
      (boundedConstructible _).ι ⋙ (tensorRight (arithmeticFourierKernelSheaf ψ)).mapDerivedCategory :=
  Functor.isoWhiskerLeft (boundedConstructible _).ι (derivedTensorRightSingleIso _
    (arithmeticFourierKernelSheaf ψ) (arithmeticFourierKernelSheaf_flat ψ))

end FourierKernel

end Langlands.Henniart.Laumon

