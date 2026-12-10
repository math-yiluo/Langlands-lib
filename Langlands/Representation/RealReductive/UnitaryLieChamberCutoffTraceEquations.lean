import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffEquations
import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffTrace
import Langlands.Representation.RealReductive.UnitaryLieTraceGerms

/-!
# Characteristic commutators of the cutoff in the trace parameter

The top commutator with a characteristic multiplier differentiates in
contracted entry directions. On the cone supporting the distribution,
the negative-trace covectors of these directions are the entry covectors.
-/

open Filter Function Langlands.Analysis Langlands.Shimura
open MeasureTheory MeasureTheory.Measure MvPolynomial Set TopologicalSpace
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator Topology

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Dual" => A →L[ℝ] ℝ
local notation "EntryPart" => (Fin n × Fin n) × Bool
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤
local notation "Operators" Y => Module.End ℂ (SmoothComplexGerm Y)

open SmoothComplexGerm (eval ofFun realLinearGerm directionalOperator)
open private monomialVariable prod_monomialVariable from
  Langlands.Representation.RealReductive.UnitaryLieChamberCutoffEquations
open private traceDirection traceWeight from
  Langlands.Representation.RealReductive.UnitaryLieTraceContraction

/-- Multiply an ambient smooth germ by a characteristic coefficient. -/
def unitaryLieCharpolyMultiplierGerm (Y : A) (i : ι) (k : ℕ) : Operators Y :=
  LinearMap.mulLeft ℂ (ofFun (contDiff_unitaryLieCharpolyCoeff (n := n) i k).contDiffAt)

theorem unitaryLieCharpolyMultiplierGerm_ofFun (i : ι) (k : ℕ)
    {f : A → ℂ} {Y : A} (hf : ContDiffAt ℝ ∞ f Y) :
    unitaryLieCharpolyMultiplierGerm Y i k (ofFun hf) =
      ofFun ((contDiff_unitaryLieCharpolyCoeff i k).contDiffAt.mul hf) := rfl

private theorem aeval_realLinearGerm_val {σ : Type*} (Y : A) (q : σ → Dual)
    (P : MvPolynomial σ ℂ) :
    (MvPolynomial.aeval (realLinearGerm Y ∘ q) P : SmoothComplexGerm Y).val =
      ((fun X : A => MvPolynomial.eval (fun a => (q a X : ℂ)) P) : Germ (𝓝 Y) ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    rfl
  | add P Q hP hQ =>
    simp only [map_add, Subring.coe_add, hP, hQ, ← Germ.coe_add]
    rfl
  | mul_X P a hP =>
    simp only [map_mul, Subring.coe_mul, hP, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      comp_apply, realLinearGerm, ofFun, ← Germ.coe_mul]
    rfl

private theorem unitaryLieCharpolyMultiplierGerm_eq_sum (Y : A) (i : ι) (k : Fin n) :
    let P := unitaryLieDualCharpolySymbol n k
    let hP := unitaryLieDualCharpolySymbol_isHomogeneous k
    unitaryLieCharpolyMultiplierGerm Y i k =
      ∑ d : P.support, P.coeff d • (List.ofFn fun r =>
        LinearMap.mulLeft ℂ (realLinearGerm Y
          (unitaryLieEntryCovector i (monomialVariable hP d r)))).prod := by
  let P := unitaryLieDualCharpolySymbol n k
  let hP := unitaryLieDualCharpolySymbol_isHomogeneous k
  let q := unitaryLieEntryCovector (n := n) i
  let M := (Algebra.lmul ℂ (SmoothComplexGerm Y)).comp
    (MvPolynomial.aeval (realLinearGerm Y ∘ q))
  have hM : M P = unitaryLieCharpolyMultiplierGerm Y i k := by
    change LinearMap.mulLeft ℂ (MvPolynomial.aeval (realLinearGerm Y ∘ q) P) = _
    apply congrArg (LinearMap.mulLeft ℂ)
    apply Subtype.ext
    rw [aeval_realLinearGerm_val]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (eval_unitaryLieDualCharpolySymbol i k)
  have hPsum : P = ∑ d : P.support, P.coeff d •
      (List.ofFn fun r => MvPolynomial.X (monomialVariable hP d r)).prod := by
    calc
      P = ∑ d : P.support, MvPolynomial.monomial d.val (P.coeff d) := by
        have h := P.as_sum
        rw [← Finset.sum_coe_sort] at h
        exact h
      _ = _ := Finset.sum_congr rfl fun d _ => by
        rw [List.prod_ofFn, prod_monomialVariable, Finsupp.prod,
          MvPolynomial.prod_X_pow_eq_monomial, Algebra.smul_def,
          MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
  change unitaryLieCharpolyMultiplierGerm Y i k = _
  rw [← hM]
  conv_lhs => rw [hPsum]
  simp only [_root_.map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def, M,
    AlgHom.comp_apply, MvPolynomial.aeval_X]
  rfl

private theorem eval_smul (Y : A) (a : ℂ) (b : SmoothComplexGerm Y) :
    eval Y (a • b) = a * eval Y b := by
  rw [Algebra.smul_def, map_mul, ← SmoothComplexGerm.ofFun_const, SmoothComplexGerm.eval_ofFun]

private theorem eval_unitaryLieCharpolyCommutator (Y : A) (i : ι) (k : Fin n)
    {f : A → ℂ} (hf : ContDiffAt ℝ ∞ f Y) :
    let j := n - (k : ℕ)
    let P := unitaryLieDualCharpolySymbol n k
    let hP := unitaryLieDualCharpolySymbol_isHomogeneous k
    let δ := associativeCommutator (R := ℂ) (unitaryLieTraceLaplacianGerm p Y)
    eval Y (((δ ^ j) (unitaryLieCharpolyMultiplierGerm Y i k)) (ofFun hf)) =
      ((j.factorial : ℂ) * 2 ^ j) * ∑ d : P.support, P.coeff d * iteratedFDeriv ℝ j f Y
        (fun r => unitaryLieTraceGradient p (unitaryLieEntryCovector i (monomialVariable hP d r))) := by
  let j := n - (k : ℕ)
  let P := unitaryLieDualCharpolySymbol n k
  let hP := unitaryLieDualCharpolySymbol_isHomogeneous k
  let δ := associativeCommutator (R := ℂ) (unitaryLieTraceLaplacianGerm p Y)
  let q (d : P.support) (r : Fin j) := unitaryLieEntryCovector i (monomialVariable hP d r)
  have hδ (d : P.support) :
      (δ ^ j) ((List.ofFn fun r => LinearMap.mulLeft ℂ (realLinearGerm Y (q d r))).prod) =
        ((j.factorial : ℂ) * 2 ^ j) •
          (List.ofFn fun r => directionalOperator Y (unitaryLieTraceGradient p (q d r))).prod := by
    simpa only [List.length_ofFn, List.map_ofFn, Function.comp_def, δ, unitaryLieTraceLaplacianGerm,
      unitaryLieTraceGradient] using
      SmoothComplexGerm.quadraticOperator_commutator_prod_realLinearGerm Y
        (traceDirection p) (traceWeight p) (List.ofFn (q d))
  change eval Y (((δ ^ j) (unitaryLieCharpolyMultiplierGerm Y i k)) (ofFun hf)) = _
  have hM : unitaryLieCharpolyMultiplierGerm Y i k =
      ∑ d : P.support, P.coeff d •
        (List.ofFn fun r => LinearMap.mulLeft ℂ (realLinearGerm Y (q d r))).prod :=
    unitaryLieCharpolyMultiplierGerm_eq_sum Y i k
  rw [hM, _root_.map_sum]
  simp only [map_smul, hδ, LinearMap.sum_apply, LinearMap.smul_apply, _root_.map_sum, eval_smul,
    SmoothComplexGerm.eval_prod_directionalOperator, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _

private theorem iteratedFDeriv_unitaryLieChamberCutoffTraceFunction
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) (Y : A) (hY : Y ∈ unitaryLiePositiveTraceParameters p)
    {j : ℕ} (v : Fin j → A) :
    iteratedFDeriv ℝ j (unitaryLieChamberCutoffTraceFunction μ w φ) Y v =
      iteratedFDeriv ℝ j (unitaryLieChamberCutoffTransform μ w φ)
        (unitaryLieNegativeTraceCovector Y) (fun r => unitaryLieNegativeTraceCovector (v r)) := by
  let L : A →L[ℝ] Dual := unitaryLieNegativeTraceCovector
  let U := unitaryLiePositiveDualCone (n := n) p
  have hU : IsOpen U := isOpen_unitaryLiePositiveDualCone p
  have hV : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right
    (contDiffOn_unitaryLieChamberCutoffTransform μ w hw hθ φ)
    hU.uniqueDiffOn hV.uniqueDiffOn (x := Y) hY (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j hV hY, iteratedFDerivWithin_of_isOpen j hU hY] at h
  exact congrArg (fun D : A [×j]→L[ℝ] ℂ => D v) h

/-- The top trace-Laplacian commutator of a nonleading characteristic
multiplier vanishes on the cutoff in the trace parameter. -/
theorem eval_unitaryLieCharpolyCommutator_cutoffTrace_eq_zero
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) (Y : A) (hY : Y ∈ unitaryLiePositiveTraceParameters p)
    (i : ι) (k : Fin n)
    (hf : ContDiffAt ℝ ∞ (unitaryLieChamberCutoffTraceFunction μ w φ) Y) :
    eval Y ((((associativeCommutator (R := ℂ) (unitaryLieTraceLaplacianGerm p Y)) ^ (n - (k : ℕ)))
      (unitaryLieCharpolyMultiplierGerm Y i k)) (ofFun hf)) = 0 := by
  rw [eval_unitaryLieCharpolyCommutator]
  simp_rw [iteratedFDeriv_unitaryLieChamberCutoffTraceFunction μ w hw hθ φ Y hY]
  let v (a : EntryPart) : Dual := unitaryLieNegativeTraceCovector
    (unitaryLieTraceGradient p (unitaryLieEntryCovector i a))
  have hv (a : EntryPart) : EqOn (v a) (unitaryLieEntryCovector i a) (unitaryLiePositiveCone p) :=
    fun _ hX => unitaryLieNegativeTraceCovector_traceGradient _
      (productUnitaryInvolution_eq_neg_of_mem_positiveCone hX)
  have h := unitaryLieCutoffHomogeneousDerivative_charpoly_eq_zero μ w hw hθ φ
    (unitaryLieNegativeTraceCovector Y) hY i k v hv
  change _ * unitaryLieCutoffHomogeneousDerivative (unitaryLieDualCharpolySymbol_isHomogeneous k)
    v (unitaryLieChamberCutoffTransform μ w φ) (unitaryLieNegativeTraceCovector Y) = 0
  rw [h, mul_zero]

end

end Langlands.RealReductive
