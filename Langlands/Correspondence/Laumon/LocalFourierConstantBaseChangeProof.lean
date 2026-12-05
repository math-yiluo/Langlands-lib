import Langlands.Correspondence.Laumon.LocalFourierKernelChange
import Langlands.Correspondence.Laumon.ChartRationalBaseChangeMain
import Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleProof
import Langlands.Tactic.ApplySyntactic

/-!
# Proof of the constant base change of the local Fourier transforms

Laumon (2.5.2): the local Fourier transforms commute with finite constant base change of the
target trait inside the fixed geometric constants. The system of the local Fourier chart is the
system of `exists_isSystem_chartCone`, whose maps and actions are transported from the
specialization cones; the rational base change property then follows from
`isChartRationalBaseChange_of_chartCone` with the identification of the local kernels given by
`extensionKernelPullbackIso` and the base change of the arithmetic Fourier kernel.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived


namespace Langlands.Henniart.Laumon

open private nonempty_kernelChangeObjIso constantMap
  from Langlands.Correspondence.Laumon.FourierFiniteBaseChange

/-- The arithmetic Fourier kernels over `k` and `k₁` correspond under the finite constant base
change of the plane, for a character `ψ₁` over `k₁` equal to `ψ ∘ Tr_{k₁/k}`. -/
private theorem nonempty_kernelChangeObjIso_trace (k k₁ : Type u) [Field k] [Fintype k]
    [Field k₁] [Fintype k₁] [Algebra k k₁] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar k₁ ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ)) (ψ₁ : AddChar k₁ (PadicAlgCl ℓ))
    (hψ : ψ₁ = ψ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom) :
    Nonempty (((schemeUpperStar ℓ (fourierPlaneBaseChange k k₁)).obj
      (arithmeticFourierKernel k ℓ ψ)).obj ≅ (arithmeticFourierKernel k₁ ℓ ψ₁).obj) := by
  subst hψ
  refine nonempty_kernelChangeObjIso k k₁ ℓ ψ _
    ((CondensedRing.upperStarEqToIso (Profinite.padicAlgClRingObj ℓ) ?_).app _ ≪≫
      artinSchreierTraceBaseChangeIso k k₁ ℓ ψ)
  rfl

attribute [-instance] CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option maxHeartbeats 1000000 in
/-- Laumon (2.5.2): the local Fourier transforms commute with finite constant base change. -/
theorem localFourierConstantBaseChange : LocalFourierConstantBaseChangeStatement.{u} := by
  intro k _ _ ℓ _ _ ψ k₁ _ _ _ hk₁ hc
  obtain ⟨S, hS, hM, hA⟩ := exists_isSystem_chartCone (endStrictRingHom k) (localFourierChart k)
    strictTraitGenericPointsWeaklyEtale
  refine ⟨⟨S, hS⟩, fun φ => ⟨exists_isLocalFourierChangedPlaneMap k₁ hk₁ hc φ, fun p₁ hp₁ => ?_⟩⟩
  obtain ⟨eW⟩ := nonempty_kernelChangeObjIso_trace k k₁ ℓ ψ
    (ψ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom) rfl
  apply_syntactic @isChartRationalBaseChange_of_chartCone
  · exact strictTraitGenericPointsWeaklyEtale
  · apply_syntactic extensionKernelPullbackIso ℓ (puncturedEndToTrait k .zero)
      (φ.inclusion k ≫ localFourierSource k) (φ.inclusion k)
      (chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k))
      (pullback.fst _ _) (φ.changedInclusion k k₁) (isPullback_changedDomain k₁ φ)
      _ (changedDomain_source k₁ φ) (φ.planeMap k) p₁ (fourierPlaneBaseChange k k₁) hp₁.1
      _ _ (eqToIso (schemeUpperStar_obj_obj ℓ (fourierPlaneBaseChange k k₁)
        (arithmeticFourierKernel k ℓ ψ)) ≪≫ eW)
  · exact hM _
  · exact hA _

end Langlands.Henniart.Laumon
