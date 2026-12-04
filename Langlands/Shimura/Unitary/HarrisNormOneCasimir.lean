import Langlands.Algebra.CentralLieProjection
import Langlands.Shimura.Unitary.HarrisAdaptedCasimir
import Langlands.Shimura.Unitary.HarrisCasimirAnnihilation
import Langlands.Shimura.Unitary.SimilitudeNormOneRelativeCohomology

/-! # A norm-one sum of squares for the Harris real quotient -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Algebra.LieCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "R" => (ℝ ⊗[ℚ] A)
local notation "𝔤" => D.realLieAlgebra
local notation "𝔤ℂ" => D.complexLieAlgebra
local notation "Z" => D.positiveRealScalarLieGenerator
local notation "ν" => (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "ιℂ" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤ℂ)

/-- Subtracting the scalar direction projects the real Lie algebra to the
kernel of the multiplier differential. -/
def normOneRealLieProjection : 𝔤 →ₗ[ℝ] 𝔤 :=
  LinearMap.id - ((1 / 2 : ℝ) • ν).smulRight Z

theorem normOneRealLieProjection_apply (X : 𝔤) :
    D.normOneRealLieProjection X = X - (ν X / 2) • Z := by
  change X - ((1 / 2 : ℝ) * ν X) • Z = _
  rw [one_div, inv_mul_eq_div]

theorem lieMultiplier_normOneRealLieProjection (X : 𝔤) :
    ν (D.normOneRealLieProjection X) = 0 := by
  rw [normOneRealLieProjection_apply, map_sub, map_smul,
    D.lieMultiplier_positiveRealScalarLieGenerator, smul_eq_mul]
  ring

theorem normOneRealLieProjection_range :
    LinearMap.range D.normOneRealLieProjection = LinearMap.ker ν := by
  apply le_antisymm
  · rintro _ ⟨X, rfl⟩
    exact LinearMap.mem_ker.mpr (D.lieMultiplier_normOneRealLieProjection X)
  · intro X hX
    exact ⟨X, by rw [normOneRealLieProjection_apply, LinearMap.mem_ker.mp hX,
      zero_div, zero_smul, sub_zero]⟩

theorem normOneRealLieProjection_mem_centralizer {X : 𝔤} (hX : X ∈ D.archimedeanCentralizerLie C) :
    D.normOneRealLieProjection X ∈ D.archimedeanCentralizerLie C := by
  rw [normOneRealLieProjection_apply]
  have hZ : Z ∈ D.archimedeanCentralizerLie C := by
    intro z
    change (1 : R) * D.kottwitzRealHom C z = D.kottwitzRealHom C z * 1
    rw [one_mul, mul_one]
  exact (D.archimedeanCentralizerLie C).sub_mem hX
    ((D.archimedeanCentralizerLie C).smul_mem _ hZ)

private theorem lie_positiveRealScalarGenerator (Y : 𝔤) : ⁅Y, Z⁆ = 0 := by
  apply Subtype.ext
  change (Y : R) * 1 - 1 * Y = 0
  rw [mul_one, one_mul, sub_self]

private theorem complexLie_positiveRealScalarGenerator (Y : 𝔤ℂ) :
    ⁅Y, (1 : ℂ) ⊗ₜ[ℝ] Z⁆ = 0 := by
  induction Y using TensorProduct.inductionOn with
  | tmul c Y =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, lie_positiveRealScalarGenerator D, TensorProduct.tmul_zero]
  | add y z hy hz => rw [add_lie, hy, hz, add_zero]

variable (hn : 0 < n)

local notation "p" => (D.actualUnitaryPairInclusion C).lieHom.comp
  (D.actualUnitaryPairProjection C hn).lieHom

private theorem normOneComplexProjection_tmul (X : 𝔤) :
    p ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] D.normOneRealLieProjection X := by
  have h := D.sub_actualUnitaryLieProjection_eq_smul C hn ((1 : ℂ) ⊗ₜ[ℝ] X)
  rw [← LieHom.comp_apply, D.complexLieChartEquiv_tmul C, one_smul,
    HarrisLieAlgebra.factor_mk] at h
  have hs : ((ν X : ℂ) / 2) • ((1 : ℂ) ⊗ₜ[ℝ] Z) = (1 : ℂ) ⊗ₜ[ℝ] ((ν X / 2) • Z) := by
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul,
      mul_one, mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [normOneRealLieProjection_apply, TensorProduct.tmul_sub, ← hs, ← h]
  abel

private theorem normOneEnvelopingProjection_mem_center
    {x : D.EnvelopingAlgebra} (hx : x ∈ Subalgebra.center ℂ D.EnvelopingAlgebra) :
    UniversalEnvelopingAlgebra.lift ℂ ((ιℂ).comp p) x ∈
      Subalgebra.center ℂ D.EnvelopingAlgebra := by
  apply lift_lieProjection_mem_center p _ hx
  intro X Y
  rw [LieHom.comp_apply, D.sub_actualUnitaryLieProjection_eq_smul C hn, lie_smul,
    complexLie_positiveRealScalarGenerator D, smul_zero]

include hn in
/-- In the compact quotient one may use a spanning family of actual norm-one
directions whose signed sum of squares is central in the full enveloping algebra. -/
theorem exists_harrisNormOneAdaptedCasimir [Module.Finite ℚ A] :
    ∃ (m : ℕ) (X : Fin m → 𝔤) (J : Finset (Fin m)),
      Submodule.span ℝ (Set.range X) = LinearMap.ker ν ∧
      (∀ j ∈ J, X j ∈ D.archimedeanCentralizerLie C) ∧
      (∑ i, D.harrisEnvelopingSquare (X i) -
        (2 : ℂ) • ∑ j ∈ J, D.harrisEnvelopingSquare (X j)) ∈
        Subalgebra.center ℂ D.EnvelopingAlgebra := by
  obtain ⟨m, X, J, hspan, hcompact, hcenter⟩ := D.exists_harrisAdaptedCasimir C
  let Y : Fin m → 𝔤 := fun i => D.normOneRealLieProjection (X i)
  refine ⟨m, Y, J, ?_, fun j hJ => D.normOneRealLieProjection_mem_centralizer C (hcompact j hJ), ?_⟩
  · change Submodule.span ℝ (Set.range (D.normOneRealLieProjection ∘ X)) = _
    rw [Set.range_comp, ← Submodule.map_span, hspan, Submodule.map_top,
      normOneRealLieProjection_range]
  · have h := D.normOneEnvelopingProjection_mem_center C hn hcenter
    simpa only [map_sub, map_sum, map_smul, map_pow, UniversalEnvelopingAlgebra.lift_ι_apply,
      LieHom.comp_apply, normOneComplexProjection_tmul D C hn, harrisEnvelopingSquare, Y] using h

end Langlands.Shimura.CentralSimpleUnitaryData
