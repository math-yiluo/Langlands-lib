import Langlands.Representation.Archimedean.Kostant.ProductHighestWeight
import Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction
import Langlands.Shimura.Unitary.SimilitudeNormOneRelativeCohomology
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Highest weight of the Harris contragredient coefficient

The matrix restriction of the Lie action in the dual infinitesimal character
condition has a dominant highest weight. The half-sum shift makes the real
coordinates of that weight strictly decreasing in each matrix factor.
-/

noncomputable section

set_option autoImplicit false

open NumberField Algebra
open scoped TensorProduct

universe u v w a h g b

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Archimedean.Kostant

private def dualLieAction {𝔤 : Type g} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {V : Type b} [AddCommGroup V] [Module ℂ V]
    (d : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) where
  toFun X := -(d X).dualMap
  map_add' X Y := by
    ext f x
    simp [LinearMap.dualMap_apply, add_comm]
  map_smul' c X := by
    ext f x
    simp [LinearMap.dualMap_apply]
  map_lie' {X Y} := by
    rw [LieHom.map_lie]
    ext f x
    simp [LieRing.of_associative_ring_bracket, LinearMap.dualMap_apply, Module.End.mul_apply,
      neg_sub]

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

set_option quotPrecheck false

local notation "I" => E →+* ℝ
local notation "V" => ℂ ⊗[L] W

/-- The Lie action used to specify the dual infinitesimal character of the coefficient. -/
def harrisCoefficientDualLie :
    D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) :=
  dualLieAction (D.coefficientLie ρ)

theorem hasDualInfinitesimalCharacter_iff_harrisCoefficientDualLie
    (P : RealRepresentation.{u,v,w,h} D C) :
    HasDualInfinitesimalCharacter D C ρ P ↔
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra), ∃ c : ℂ,
        UniversalEnvelopingAlgebra.lift ℂ (harrisCoefficientDualLie D ρ) z = c • 1 ∧
        UniversalEnvelopingAlgebra.lift ℂ P.lie z = c • 1 :=
  Iff.rfl

/-- The Lie action on the dual coefficient in the matrix factors of the Harris chart. -/
def harrisCoefficientDualMatrixLie :
    GLProd ℂ (fun _ : I => n) →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) :=
  (harrisCoefficientDualLie D ρ).comp
    ((D.complexLieChartEquiv C).symm.toLieHom.comp (harrisUnitaryLieInclusion n I))

theorem harrisCoefficientDualMatrixLie_apply (X : GLProd ℂ (fun _ : I => n))
    (f : Module.Dual ℂ V) (x : V) :
    harrisCoefficientDualMatrixLie D C ρ X f x =
      -f (D.coefficientLie ρ ((D.complexLieChartEquiv C).symm (HarrisLieAlgebra.mk 0 X)) x) :=
  rfl

/-- The contragredient coefficient appearing in the packet conditions has a highest weight
on the matrix factors of the Harris chart, with nonnegative integral differences in each
factor and strictly decreasing real coordinates after the half-sum shift. -/
theorem exists_harrisCoefficientDualHighestWeight [FiniteDimensional L W]
    (hρ : IsIrreducibleCoefficient D ρ) :
    ∃ (f : Module.Dual ℂ V) (wt : I → Fin n → ℂ),
      IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ) wt f ∧
      (∀ (i : I) (p q : Fin n), p < q → ∃ k : ℕ, wt i p - wt i q = (k : ℂ)) ∧
      ∀ i : I, StrictAnti fun p : Fin n => (wt i p + (((n : ℂ) - 1) / 2 - (p.val : ℂ))).re := by
  classical
  let : Nontrivial V := nontrivial_of_isIrreducibleCoefficient D ρ hρ
  obtain ⟨f, wt, hwt, hdiff⟩ := exists_productHighestWeight (harrisCoefficientDualMatrixLie D C ρ)
  exact ⟨f, wt, hwt, hdiff, productHighestWeight_shift_strictAnti hdiff⟩

end Langlands.Shimura.KottwitzReal
