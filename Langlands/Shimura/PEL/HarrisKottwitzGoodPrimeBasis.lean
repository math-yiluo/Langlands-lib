import Langlands.Shimura.PEL.HarrisKottwitzIntegralGlobalDeterminant
import Langlands.Shimura.Unitary.HarrisClozelDivisionGoodLevels

/-! # The order basis and the trace pairing at good Harris primes -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField MeasureTheory Filter
open Langlands.Global Langlands.PrimeLocalIntegers
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.HarrisClozel
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "O" => D.harrisHodgePELIntegralOrder C
local notation "bInt" => D.harrisHodgePELIntegralBasis C

omit [IsCMField F] [IsScalarTower ℚ F A] in
private theorem span_integralBasis :
    Submodule.span ℤ (Set.range fun i => (bInt i : A)) = (O).toSubmodule := by
  change Submodule.span ℤ (Set.range ((O).val ∘ bInt)) = _
  rw [Set.range_comp]
  change Submodule.span ℤ ((O).val.toLinearMap '' Set.range bInt) = _
  rw [← Submodule.map_span, (bInt).span_eq, Submodule.map_top]
  ext x
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- The basis of the integral Harris order, viewed as a rational basis of the algebra. -/
def harrisOrderRatBasis : Module.Basis (D.IntegralBasisIndex C) ℚ A :=
  Module.Basis.mk (D.linearIndependent_rat_integralBasis C) (by
    rw [← Submodule.span_span_of_tower ℤ, span_integralBasis D C,
      Submodule.IsLattice.span_eq_top])

omit [IsCMField F] [IsScalarTower ℚ F A] in
@[simp] theorem harrisOrderRatBasis_apply (i : D.IntegralBasisIndex C) :
    D.harrisOrderRatBasis C i = (bInt i : A) :=
  Module.Basis.mk_apply _ _ i

variable (p : ℕ) [Fact p.Prime]

local notation "Rp" => PrimeLocalIntegers p

private local instance : IsScalarTower Rp ℚ A :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance : Module.IsTorsionFree Rp ℚ where
  isSMulRegular r hr a b hab := by
    have h : toRat p r ≠ 0 := by
      intro hz
      exact (isRegular_iff_ne_zero.mp hr) (toRat_injective (hz.trans (map_zero _).symm))
    change r • a = r • b at hab
    rw [smul_eq_toRat_smul, smul_eq_toRat_smul] at hab
    exact mul_left_cancel₀ h (by simpa only [smul_eq_mul] using hab)

/-- The localization of the integral Harris order at the rational prime `p`. -/
def harrisOrderPrimeLocal : Subalgebra Rp A :=
  Algebra.adjoin Rp (O : Set A)

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The localized order is the scalar span of the integral order. -/
theorem harrisOrderPrimeLocal_toSubmodule : (D.harrisOrderPrimeLocal C p).toSubmodule =
    Submodule.span Rp (O : Set A) := by
  apply Algebra.adjoin_eq_span_of_subset
  rw [show Submonoid.closure (O : Set A) = (O).toSubmonoid from (O).toSubmonoid.closure_eq]
  exact Submodule.subset_span

omit [IsCMField F] [IsScalarTower ℚ F A] in
theorem span_harrisOrderRatBasis_primeLocal :
    Submodule.span Rp (Set.range (D.harrisOrderRatBasis C)) =
      (D.harrisOrderPrimeLocal C p).toSubmodule := by
  rw [harrisOrderPrimeLocal_toSubmodule, ← Submodule.span_span_of_tower ℤ Rp
      (Set.range (D.harrisOrderRatBasis C)),
    show Set.range (D.harrisOrderRatBasis C) = Set.range (fun i => (bInt i : A)) from
      congrArg Set.range (funext (D.harrisOrderRatBasis_apply C)), span_integralBasis D C,
    Subalgebra.coe_toSubmodule]

/-- The localized order has the same basis as the global order. -/
def harrisOrderPrimeLocalBasis : Module.Basis (D.IntegralBasisIndex C) Rp
    (D.harrisOrderPrimeLocal C p) :=
  ((D.harrisOrderRatBasis C).restrictScalars Rp).map
    (LinearEquiv.ofEq _ _ (D.span_harrisOrderRatBasis_primeLocal C p))

omit [IsCMField F] [IsScalarTower ℚ F A] in
theorem harrisOrderPrimeLocal_mem_iff (a : A) :
    a ∈ D.harrisOrderPrimeLocal C p ↔
      ∀ i, (D.harrisOrderRatBasis C).repr a i ∈ Set.range (algebraMap Rp ℚ) := by
  change a ∈ (D.harrisOrderPrimeLocal C p).toSubmodule ↔ _
  rw [← D.span_harrisOrderRatBasis_primeLocal C p]
  exact (D.harrisOrderRatBasis C).mem_span_iff_repr_mem Rp a

omit [IsCMField F] [IsScalarTower ℚ F A] in
@[simp] theorem harrisOrderPrimeLocalBasis_apply (i : D.IntegralBasisIndex C) :
    (D.harrisOrderPrimeLocalBasis C p i : A) = (bInt i : A) := by
  rw [harrisOrderPrimeLocalBasis, Module.Basis.map_apply]
  trans ((D.harrisOrderRatBasis C).restrictScalars Rp i : A)
  · rfl
  · rw [Module.Basis.restrictScalars_apply, harrisOrderRatBasis_apply]

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The positive involution preserves the localized order. -/
theorem harrisOrderPrimeLocal_involution_mem (a : A) (ha : a ∈ D.harrisOrderPrimeLocal C p) :
    (D.harrisHodgePELAlgebra C).involution a ∈ D.harrisOrderPrimeLocal C p := by
  let σ := (D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution
  change σ a ∈ (D.harrisOrderPrimeLocal C p).toSubmodule
  change a ∈ (D.harrisOrderPrimeLocal C p).toSubmodule at ha
  rw [harrisOrderPrimeLocal_toSubmodule] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
      exact Submodule.subset_span ((D.involution_mem_harrisHodgePELIntegralOrder C x).2 hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
      rw [smul_eq_toRat_smul, map_smul, ← smul_eq_toRat_smul]
      exact Submodule.smul_mem _ r hx

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The localized order spans the algebra over the rational numbers. -/
theorem harrisOrderPrimeLocal_span :
    Submodule.span ℚ (D.harrisOrderPrimeLocal C p : Set A) = ⊤ := by
  change Submodule.span ℚ ((D.harrisOrderPrimeLocal C p).toSubmodule : Set A) = ⊤
  rw [harrisOrderPrimeLocal_toSubmodule, Submodule.span_span_of_tower Rp]
  exact Submodule.IsLattice.span_eq_top (M := (O).toSubmodule)

variable [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]

omit [IsCMField F] in
/-- At almost every place the unramified charts can be chosen integral in the
rational basis of the Harris order. -/
theorem eventually_integralHarrisOrderChart :
    ∀ᶠ v : Langlands.Global.FinitePlace ℚ in cofinite, IsUnramifiedAt v F ∧
      ∃ chart : UnramifiedChart D.toSecondKindInvolution v n,
        chart.isIntegralIn (D.harrisOrderRatBasis C) := by
  let : FiniteDimensional F A := D.finite
  let b := D.harrisOrderRatBasis C
  let b' := divisionIntegralBasis F A
  filter_upwards [eventually_isDivisionGoodPlace D,
    eventually_baseChange_repr_integral b b', eventually_baseChange_repr_integral b' b]
    with v hv h₁ h₂
  obtain ⟨hunr, chart, hc⟩ := hv
  exact ⟨hunr, chart, fun x => (hc x).trans ⟨h₁ x, h₂ x⟩⟩

end Langlands.Shimura.CentralSimpleUnitaryData
