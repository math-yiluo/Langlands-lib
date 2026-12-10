import Langlands.Shimura.PEL.HarrisKottwitzGoodPrimeBasis
import Langlands.Shimura.PEL.HarrisAuxiliaryPrimeFrames
import Langlands.AbelianScheme.Tate.PrimeLocalizedHom
import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/-! # The completed Harris order and its trace dual -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Filter
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.PrimeLocalIntegers
open AlgebraInvolution KottwitzUnramified KottwitzUnramified.PadicCharts
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

local instance (v : Langlands.Global.FinitePlace ℚ) : Algebra ℚ (v.adicCompletion ℚ) :=
  instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "b" => D.harrisOrderRatBasis C

/-- The left trace-dual basis of the rational Harris order basis. -/
def harrisOrderRatDualBasis : Module.Basis (D.IntegralBasisIndex C) ℚ A :=
  (D.harrisHodgePELForm C).dualBasis (D.harrisHodgePELForm_nondegenerate C) b

local notation "bDual" => D.harrisOrderRatDualBasis C

omit [IsScalarTower ℚ F A] in
/-- Outside a finite set of places the order basis and the trace-dual basis
give the same integral vectors in the completed algebra. -/
theorem eventually_harrisOrder_dualCoordinates :
    ∀ᶠ v : Langlands.Global.FinitePlace ℚ in cofinite,
      ∀ x : v.adicCompletion ℚ ⊗[ℚ] A,
        (∀ i, ((b).baseChange (v.adicCompletion ℚ)).repr x i ∈ v.adicCompletionIntegers ℚ) ↔
        ∀ i, ((bDual).baseChange (v.adicCompletion ℚ)).repr x i ∈ v.adicCompletionIntegers ℚ := by
  filter_upwards [HarrisClozel.eventually_baseChange_repr_integral bDual b,
    HarrisClozel.eventually_baseChange_repr_integral b bDual] with v h h'
  exact fun x => ⟨h x, h' x⟩

variable (p : ℕ) [Fact p.Prime]

local notation "Qp" => ℚ_[p]
local notation "Zp" => ℤ_[p]
local notation "Bp" => Qp ⊗[ℚ] A
local notation "v" => rationalPrimePlace p
private def padicToPlace : Qp →ₐ[ℚ] (v).adicCompletion ℚ :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)).toAlgEquiv.toAlgHom

/-- The completed lattice spanned by the integral Harris order basis. -/
def harrisOrderPadicLattice : Submodule Zp Bp :=
  Submodule.span Zp (Set.range ((b).baseChange Qp))

local notation "Λ" => D.harrisOrderPadicLattice C p

omit [IsScalarTower ℚ F A] in
theorem harrisOrderPadicLattice_fg : (Λ).FG :=
  Submodule.fg_span (Set.finite_range _)

omit [IsScalarTower ℚ F A] in
theorem harrisOrderPadicLattice_span : Submodule.span Qp (Λ : Set Bp) = ⊤ := by
  rw [harrisOrderPadicLattice, Submodule.span_span_of_tower Zp, Module.Basis.span_eq]

omit [IsScalarTower ℚ F A] in
theorem mem_harrisOrderPadicLattice_iff (x : Bp) :
    x ∈ Λ ↔ ∀ i, ((b).baseChange Qp).repr x i ∈ (algebraMap Zp Qp).range :=
  ((b).baseChange Qp).mem_span_iff_repr_mem Zp x

private theorem integralCoefficients_change {ι : Type} (b' : Module.Basis ι ℚ A) (x : Bp) :
    (∀ i, (b'.baseChange ((v).adicCompletion ℚ)).repr
        (changeCoefficients (padicToPlace p) x) i ∈ (v).adicCompletionIntegers ℚ) ↔
      ∀ i, (b'.baseChange Qp).repr x i ∈ (algebraMap Zp Qp).range := by
  refine forall_congr' fun i => ?_
  have h := repr_changeCoefficients b' (padicToPlace p) x i
  exact (Eq.to_iff (congrArg (· ∈ (v).adicCompletionIntegers ℚ) h)).trans
    (adicCompletionEquiv_mem_adicCompletionIntegers_iff p _)

/-- Integral charts carry the completed lattice onto the product matrix order. -/
theorem mem_harrisOrderPadicLattice_iff_chart
    (c : UnramifiedChart D.toSecondKindInvolution v n) (hc : c.isIntegralIn b) (x : Bp) :
    x ∈ Λ ↔ padicMatrixChart c.charts x ∈ integralMatrixOrder p F n :=
  (D.mem_harrisOrderPadicLattice_iff C p x).trans
    (padicMatrixChart_mem_integralMatrixOrder_iff b p hc x).symm

omit [IsScalarTower ℚ F A] in
/-- The completed lattice is the `ℤ_p`-span of the localized order. -/
theorem harrisOrderPadicLattice_eq_span_localOrder :
    Λ = Submodule.span Zp
      ((fun a : A => (1 : Qp) ⊗ₜ[ℚ] a) '' (D.harrisOrderPrimeLocal C p : Set A)) := by
  apply le_antisymm
  · rw [harrisOrderPadicLattice, Submodule.span_le]
    rintro - ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨D.harrisOrderPrimeLocalBasis C p i, (D.harrisOrderPrimeLocalBasis C p i).property, ?_⟩
    rw [Module.Basis.baseChange_apply, harrisOrderPrimeLocalBasis_apply, harrisOrderRatBasis_apply]
  · rw [Submodule.span_le]
    rintro - ⟨a, ha, rfl⟩
    apply (D.mem_harrisOrderPadicLattice_iff C p _).2
    intro i
    obtain ⟨r, hr⟩ := (D.harrisOrderPrimeLocal_mem_iff C p a).1 ha i
    refine ⟨toPadicInt p r, ?_⟩
    rw [algebraMap_toPadicInt, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    exact congrArg (algebraMap ℚ Qp) hr

local notation "ψp" => D.harrisHodgePELFormBaseChange C Qp

omit [IsScalarTower ℚ F A] in
private theorem baseChange_dualBasis :
    (bDual).baseChange Qp =
      (ψp).dualBasis (D.harrisHodgePELFormBaseChange_nondegenerate C Qp) ((b).baseChange Qp) := by
  apply DFunLike.coe_injective
  funext i
  let d := (ψp).dualBasis (D.harrisHodgePELFormBaseChange_nondegenerate C Qp) ((b).baseChange Qp)
  apply d.repr.injective
  ext j
  change d.repr ((bDual).baseChange Qp i) j = d.repr (d i) j
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  rw [LinearMap.BilinForm.dualBasis_repr_apply, Module.Basis.baseChange_apply,
    Module.Basis.baseChange_apply, D.harrisHodgePELFormBaseChange_tmul]
  rw [show D.harrisHodgePELForm C (bDual i) (b j) = if j = i then 1 else 0 from
    LinearMap.BilinForm.apply_dualBasis_left (D.harrisHodgePELForm_nondegenerate C) b i j]
  by_cases h : j = i
  · subst j
    simp
  · simp [h, Ne.symm h]

omit [IsScalarTower ℚ F A] in
/-- Integral coordinates for the rational basis and its trace dual give
self-duality of the completed Harris order lattice. -/
theorem harrisOrderPadicLattice_selfDual
    (h : ∀ x : (v).adicCompletion ℚ ⊗[ℚ] A,
      (∀ i, ((b).baseChange ((v).adicCompletion ℚ)).repr x i ∈ (v).adicCompletionIntegers ℚ) ↔
      ∀ i, ((bDual).baseChange ((v).adicCompletion ℚ)).repr x i ∈ (v).adicCompletionIntegers ℚ)
    (x : Bp) : x ∈ Λ ↔ ∀ y ∈ Λ, (ψp) x y ∈ (algebraMap Zp Qp).range := by
  change x ∈ Λ ↔ ∀ y ∈ Λ, ∃ r : Zp, algebraMap Zp Qp r = (ψp) x y
  simp_rw [← Submodule.mem_one (R := Zp), ← LinearMap.BilinForm.mem_dualSubmodule]
  rw [harrisOrderPadicLattice, LinearMap.BilinForm.dualSubmodule_span_of_basis
    _ (D.harrisHodgePELFormBaseChange_nondegenerate C Qp), ← baseChange_dualBasis]
  rw [((b).baseChange Qp).mem_span_iff_repr_mem Zp x,
    ((bDual).baseChange Qp).mem_span_iff_repr_mem Zp x]
  exact (integralCoefficients_change p b x).symm.trans
    ((h (changeCoefficients (padicToPlace p) x)).trans (integralCoefficients_change p bDual x))

end Langlands.Shimura.CentralSimpleUnitaryData
