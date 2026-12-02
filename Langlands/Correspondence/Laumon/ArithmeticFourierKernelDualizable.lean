import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.WeilTensorDegreeZero
import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.Dualizable
import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# The arithmetic Fourier kernel is dualizable

The arithmetic Fourier kernel `Lψ(xx')` on `A × A'` (`arithmeticFourierKernelSheaf`) has an
inverse for the tensor product, the kernel of the inverse character, by the tensor-inverse clause
of the Artin–Schreier kernel package `Etale.prop_kernel_lisse` of the Weil conjectures package.
An invertible object is dualizable. The kernel placed in degree zero in the derived category
(`arithmeticFourierKernel`) is then dualizable, as is each of its derived pullbacks.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

omit [Fact (ringChar k ≠ ℓ)] in
/-- The arithmetic Fourier kernel sheaf is dualizable, with the kernel of the inverse character
as its dual. -/
theorem isDualizable_arithmeticFourierKernelSheaf (ψ : AddChar k (PadicAlgCl ℓ)) :
    IsDualizable (arithmeticFourierKernelSheaf ψ) := by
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
  exact isDualizable_of_tensorIso e (β_ _ _ ≪≫ e)

/-- The arithmetic Fourier kernel, a sheaf placed in degree zero, is dualizable in the derived
category. -/
theorem isDualizable_arithmeticFourierKernel (ψ : AddChar k (PadicAlgCl ℓ)) :
    IsDualizable (arithmeticFourierKernel k ℓ ψ).obj := by
  let := DerivedCategory.braidedCategory'
    (C := CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (fourierPlane k).left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (fourierPlane k).left))
  refine IsDualizable.of_iso
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (arithmeticFourierKernelSheaf ψ)).symm
    (DerivedCategory.isDualizable_Q_obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (arithmeticFourierKernelSheaf ψ))
      0 0 fun n ↦ ?_)
  by_cases hn : n = 0
  · subst hn
    exact IsDualizable.of_iso (HomologicalComplex.singleObjXSelf _ _ _).symm
      (isDualizable_arithmeticFourierKernelSheaf ψ)
  · exact IsZero.isDualizable (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)

/-- Every derived pullback of the arithmetic Fourier kernel is dualizable. -/
theorem isDualizable_upperStar_arithmeticFourierKernel (ψ : AddChar k (PadicAlgCl ℓ))
    {Y : Scheme.{u}} (q : Y ⟶ (fourierPlane k).left) :
    IsDualizable (L((q)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (arithmeticFourierKernel k ℓ ψ).obj) :=
  (isDualizable_arithmeticFourierKernel ψ).map _

end Langlands.Henniart.Laumon
