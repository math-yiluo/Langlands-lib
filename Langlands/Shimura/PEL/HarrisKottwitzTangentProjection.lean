import Langlands.Shimura.Unitary.HarrisCentralPairCompatibility
import Langlands.Shimura.Unitary.SimilitudeLieChart
import Langlands.Shimura.Unitary.SimilitudeStabilizerChart

/-! # Tangents of the Harris stabilizer and its norm-one projection -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Gm" => HarrisRealGroup n I d
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "φ" => D.complexLieChartEquiv C
local notation "σm" => harrisArchimedeanInvolution n I d

/-- In positive rank, the real stabilizer chart preserves tangent curves, including
the derivative of the multiplier coordinate. -/
theorem isTangent_harrisChartEquiv (hn : 0 < n) {γ : ℝ → D.archimedeanCentralizer C}
    {x : D.complexLieAlgebra} (h : (D.archimedeanPair C).IsTangent γ x) :
    (harrisPair n I d).IsTangent (fun t => κ (γ t)) (φ x) := by
  let : Fintype I := Fintype.ofFinite I
  change D.archimedeanTangent C γ x at h
  obtain ⟨h0, Y, rfl, hY⟩ := h
  let g (t : ℝ) : Gm := (κ (γ t)).val
  let B (t : ℝ) : I → Mat := (g t).val.1.val
  let e := D.realMatrixEquiv C
  let X : I → Mat := e Y
  let c : ℝ := (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real Y
  have hg0 : g 0 = 1 := by
    change (harrisKInfinity n I d).subtype (κ (γ 0)) = 1
    rw [h0, map_one, map_one]
  have hentry (i : I) (a b : Fin n) : HasDerivAt (fun t => B t i a b) (X i a b) 0 := by
    let proj : (I → Mat) →ₗ[ℝ] Mat := LinearMap.proj i
    let ℓ := (Matrix.entryLinearMap ℝ ℂ a b).comp
      (proj.comp e.toLinearMap)
    have hr : HasDerivAt (fun t => (B t i a b).re) (X i a b).re 0 :=
      hY (Complex.reCLM.toLinearMap.comp ℓ)
    have hi : HasDerivAt (fun t => (B t i a b).im) (X i a b).im 0 :=
      hY (Complex.imCLM.toLinearMap.comp ℓ)
    simpa only [Pi.add_def, Complex.re_add_im] using
      hr.ofReal_comp.add (hi.ofReal_comp.mul_const Complex.I)
  change IsHarrisTangent n I d g (φ ((1 : ℂ) ⊗ₜ[ℝ] Y))
  rw [CentralSimpleUnitaryData.complexLieChartEquiv_tmul, one_smul]
  refine ⟨hg0, ?_, hentry⟩
  let S := signatureAdjoint n (if d = d then n - 1 else n)
  let SL := S.linear.toContinuousLinearMap
  let m := (Matrix.ofLinearEquiv ℝ (m := Fin n) (n := Fin n) (α := ℂ)).toContinuousLinearEquiv
  have hB : HasDerivAt (fun t => B t d) (X d) 0 :=
    m.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (hentry d a))
  have hB0 : B 0 d = 1 := by
    change (g 0).val.1.val d = 1
    rw [hg0]
    rfl
  have hXreal : φ ((1 : ℂ) ⊗ₜ[ℝ] Y) ∈ harrisRealForm n I d := by
    rw [← D.complexLieChartEquiv_image_realForm C]
    exact ⟨_, ⟨Y, rfl⟩, rfl⟩
  have hX : X d + S (X d) = algebraMap ℝ Mat c := by
    have h := congrFun hXreal.2 d
    rw [CentralSimpleUnitaryData.complexLieChartEquiv_tmul, one_smul,
      HarrisLieAlgebra.factor_mk, HarrisLieAlgebra.matrices_mk, Complex.ofReal_re] at h
    exact h
  have hprod : HasDerivAt (fun t => B t d * S (B t d)) (algebraMap ℝ Mat c) 0 := by
    have h := hB.mul (SL.hasFDerivAt.comp_hasDerivAt 0 hB)
    change HasDerivAt (fun t => B t d * S (B t d))
      (X d * S (B 0 d) + B 0 d * S (X d)) 0 at h
    simpa only [hB0, S.apply_one, mul_one, one_mul, hX] using h
  let a : Fin n := ⟨0, hn⟩
  let diagonal := (Matrix.entryLinearMap ℝ ℂ a a).toContinuousLinearMap
  have hd := diagonal.hasFDerivAt.comp_hasDerivAt 0 hprod
  change HasDerivAt (fun t => (B t d * S (B t d)) a a) (algebraMap ℝ Mat c a a) 0 at hd
  have he (t : ℝ) : (B t d * S (B t d)) a a = (((g t).val.2 : ℝ) : ℂ) := by
    have h := congrArg (fun M : I → Mat => M d a a)
      (((σm).mem_similitudes_iff (g t).val).mp (g t).property)
    change (B t d * S (B t d)) a a = algebraMap ℝ Mat ((g t).val.2 : ℝ) a a at h
    simp only [Matrix.algebraMap_matrix_apply, ↓reduceIte] at h
    exact h
  change HasDerivAt (fun t => (((g t).val.2 : ℝ) : ℂ)) (c : ℂ) 0
  simp only [he, Matrix.algebraMap_matrix_apply, ↓reduceIte] at hd
  exact hd

/-- The unitary projection of an actual stabilizer tangent and the derivative of
its positive scalar coordinate. -/
def HarrisNormOneTangentProjectionStatement (hn : 0 < n)
    (γ : ℝ → D.archimedeanCentralizer C) (x : D.complexLieAlgebra) : Prop :=
  (D.archimedeanPair C).IsTangent γ x →
    (harrisUnitaryStabilizerPair n I d).IsTangent
        (fun t => harrisKInfinityUnitaryProjection n I d hn (κ (γ t)))
        (harrisUnitaryLieProjection n I (φ x)) ∧
      HasDerivAt (fun t => ((harrisAbsMultiplierRoot n I d (κ (γ t)).val : ℝˣ) : ℝ))
        ((φ x).factor.re / 2) 0

theorem harrisNormOneTangentProjection (hn : 0 < n)
    (γ : ℝ → D.archimedeanCentralizer C) (x : D.complexLieAlgebra) :
    HarrisNormOneTangentProjectionStatement D C hn γ x := by
  let : Fintype I := Fintype.ofFinite I
  intro h
  have hm := isTangent_harrisChartEquiv D C hn h
  exact ⟨harrisUnitaryTangent_projection hn hm, harrisRoot_hasDerivAt hn hm⟩

end Langlands.Shimura.KottwitzReal
