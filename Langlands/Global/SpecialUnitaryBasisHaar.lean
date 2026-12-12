import Langlands.Global.RationalGramProductFormula
import Langlands.Global.SimilitudeRealKernelDensity
import Langlands.Shimura.PEL.HarrisKottwitzTamagawa

/-! # Rational basis normalization of special unitary Haar measures -/

noncomputable section

open Filter MeasureTheory Module
open scoped ENNReal NNReal TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

open Langlands.Global

variable {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
  {J : FinitePlace ℚ → Type*} [∀ v, TopologicalSpace (J v)] [∀ v, MeasurableSpace (J v)]
  {component : ∀ v, H → J v} {K : ∀ v, Set (J v)}
  {localHaar : ∀ v, Measure (J v)} {factor : FinitePlace ℚ → ℝ≥0} {residue : ℝ≥0}
  {μ : Measure H}

/-- Local Haar rescalings with a positive product rescale the finite
adelic product by that product. -/
theorem IsTamagawaFiniteProduct.smul_localHaar
    (h : IsTamagawaFiniteProduct component K localHaar factor residue μ)
    {a : FinitePlace ℚ → ℝ≥0} {A : ℝ≥0} (ha : HasProd a A) (hA : A ≠ 0) :
    IsTamagawaFiniteProduct component K (fun v => a v • localHaar v) factor residue (A • μ) := by
  obtain ⟨hK, hres, hcompact, hopen, hμ, hB⟩ := h
  refine ⟨hK, hres, hcompact, hopen, ?_, ?_⟩
  · rw [Measure.coe_nnreal_smul_apply]
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hA) hμ
  · intro U hU hbase _ hUc hUo
    obtain ⟨volume, hvolume, hmeasure⟩ := hB U hU hbase hUc hUo
    refine ⟨A * volume, (ha.mul hvolume).congr_fun fun v => ?_, ?_⟩
    · simp only [Measure.coe_nnreal_smul_apply, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
      ac_rfl
    · rw [Measure.coe_nnreal_smul_apply, hmeasure, ← ENNReal.coe_mul, mul_div_assoc]

/-- Removing the finite rational Gram factors multiplies the finite
adelic measure by the real rational Gram factor. -/
theorem IsTamagawaFiniteProduct.smul_inv_rationalGramFactor
    (h : IsTamagawaFiniteProduct component K localHaar factor residue μ)
    {d : ℚ} (hd : d ≠ 0) :
    IsTamagawaFiniteProduct component K
      (fun v => (RationalLattice.finiteRationalGramFactor v d)⁻¹ • localHaar v)
      factor residue (RationalLattice.realRationalGramFactor d • μ) := by
  have hr := (RationalLattice.realRationalGramFactor_pos hd).ne'
  have hp := (RationalLattice.hasProd_finiteRationalGramFactor hd).inv₀ (inv_ne_zero hr)
  rw [inv_inv] at hp
  exact h.smul_localHaar hp hr

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global.RationalLattice Langlands.LinearLieGroup

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]
  (σ ρ : AlgebraInvolution ℚ B)

local notation "BR" => ℝ ⊗[ℚ] B

private local instance : TopologicalSpace BR := moduleTopology ℝ BR
private local instance : IsModuleTopology ℝ BR := ⟨rfl⟩
private local instance : NormedRing BR := BaseChange.finiteAlgebraNormedRing ℝ BR
private local instance : NormedAlgebra ℝ BR := BaseChange.finiteAlgebraNormedAlgebra ℝ BR
private local instance : CompleteSpace BR := FiniteDimensional.complete ℝ BR
private local instance : MeasurableSpace (σ.realSpecialUnitaryUnits ρ) := borel _
private local instance : BorelSpace (σ.realSpecialUnitaryUnits ρ) := ⟨rfl⟩

/-- The real Haar measure whose identity density in the given rational
basis is one after scalar extension. -/
def realSpecialUnitaryBasisHaar {n : ℕ} (b : Basis (Fin n) ℚ ρ.rationalSpecialUnitaryLie) :
    Measure (σ.realSpecialUnitaryUnits ρ) :=
  (realRationalGramFactor (ρ.rationalSpecialUnitaryLieTraceForm.toMatrix b).det)⁻¹ •
    σ.realSpecialUnitaryTraceHaar ρ

/-- The rational basis normalization is a positive rescaling of real Haar. -/
theorem isHaarMeasure_realSpecialUnitaryBasisHaar {n : ℕ}
    (b : Basis (Fin n) ℚ ρ.rationalSpecialUnitaryLie) :
    (σ.realSpecialUnitaryBasisHaar ρ b).IsHaarMeasure := by
  let : (σ.realSpecialUnitaryTraceHaar ρ).IsHaarMeasure :=
    (σ.realSpecialUnitaryTraceHaar_spec ρ).1
  have hd := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
    ρ.rationalSpecialUnitaryLieTraceForm_nondegenerate
  exact MeasureTheory.Measure.IsHaarMeasure.nnreal_smul (μ := σ.realSpecialUnitaryTraceHaar ρ)
    (inv_ne_zero (realRationalGramFactor_pos hd).ne')

/-- After dividing out the real Gram factor, the Haar volume of a shrinking
exponential box is asymptotic to its coordinate volume. -/
theorem tendsto_realSpecialUnitaryBasisHaar {n : ℕ}
    (b : Basis (Fin n) ℚ ρ.rationalSpecialUnitaryLie) :
    let bR := (b.baseChange ℝ).map
      (Submodule.toBaseChange.toLinearEquiv ℝ ρ.rationalSpecialUnitaryLie)
    Tendsto (fun ε : ℝ => (σ.realSpecialUnitaryBasisHaar ρ b).real
      ((σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ).exponentialBox bR ε) / (2 * ε) ^ n)
      (𝓝[>] 0) (𝓝 1) := by
  let d := (ρ.rationalSpecialUnitaryLieTraceForm.toMatrix b).det
  let a := realRationalGramFactor d
  have hd : d ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
      ρ.rationalSpecialUnitaryLieTraceForm_nondegenerate
  have ha : (a : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (realRationalGramFactor_pos hd).ne'
  let bR := (b.baseChange ℝ).map
    (Submodule.toBaseChange.toLinearEquiv ℝ ρ.rationalSpecialUnitaryLie)
  have hGram : (a : ℝ) = Real.sqrt |(ρ.realSpecialUnitaryLieTraceForm.toMatrix bR).det| :=
    realRationalGramFactor_eq_sqrt_det_baseChange ρ.rationalSpecialUnitaryLie b
  have hdensity := (σ.realSpecialUnitaryTraceHaar_spec ρ).2.nnreal_smul a⁻¹
  have hlimit := IsExpLieAlgebra.HasExponentialDensity.tendsto_basis
    (σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ) hdensity bR
  rw [← hGram, mul_one, NNReal.coe_inv, inv_mul_cancel₀ ha] at hlimit
  exact hlimit

/-- The real and finite rescalings from trace Haar to rational basis Haar
cancel in the product measure. -/
theorem realSpecialUnitaryBasisHaar_prod {n : ℕ}
    (b : Basis (Fin n) ℚ ρ.rationalSpecialUnitaryLie) {H : Type*} [MeasurableSpace H]
    (μ : Measure H) [SFinite μ] :
    (σ.realSpecialUnitaryBasisHaar ρ b).prod
        (realRationalGramFactor (ρ.rationalSpecialUnitaryLieTraceForm.toMatrix b).det • μ) =
      (σ.realSpecialUnitaryTraceHaar ρ).prod μ := by
  have hd := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
    ρ.rationalSpecialUnitaryLieTraceForm_nondegenerate
  rw [realSpecialUnitaryBasisHaar, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, inv_mul_cancel₀ (realRationalGramFactor_pos hd).ne', one_smul]

end Langlands.Shimura.AlgebraInvolution
