import Langlands.Representation.RealReductive.UnitaryLieHigherRadial
import Langlands.Representation.RealReductive.UnitaryLieWeightedCartanGerms

/-!
# Characteristic differential equations on the weighted cutoff

Weighted restriction transfers the characteristic commutators on invariant
ambient functions to the Cartan. The vanishing ambient commutators yield
constant-coefficient equations for the weighted cutoff at regular angles.
-/

open Function Langlands.Analysis Langlands.Shimura MeasureTheory MeasureTheory.Measure Set
open scoped Classical ContDiff Distributions Matrix.Norms.Operator Nat

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

open SmoothComplexGerm (eval ofFun)
open private commutator_cartanCoeffSymbol from
  Langlands.Representation.RealReductive.UnitaryLieHigherRadial

private theorem contDiffOn_traceLaplacian {U : Set A} (hU : IsOpen U) {f : A → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (unitaryLieTraceLaplacian p f) U := by
  intro Z hZ
  exact (contDiffAt_unitaryLieTraceLaplacian (hf.contDiffAt (hU.mem_nhds hZ))).contDiffWithinAt

private theorem commutator_unitaryWeightedCartanGerm
    {U : Set A} (hU : IsOpen U) {η : Angles} (hη : ∀ i, Injective fun k => η (i, k))
    (hY : torusAngleMap ι n η ∈ U) (i : ι) (k j : ℕ) {f : A → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hinv : ∀ (g : G) Z, f (unitaryLieMatrixConjugation g Z) = f Z) :
    let Y := torusAngleMap ι n η
    let a := ofFun (hf.contDiffAt (hU.mem_nhds hY))
    let B := ((associativeCommutator (R := ℂ) (unitaryLieTraceLaplacianGerm p Y)) ^ j)
      (unitaryLieCharpolyMultiplierGerm Y i k)
    let C := ((associativeCommutator (R := ℂ) (coordinateGermLaplacian η)) ^ j)
      (coordinateGermMultiplication η (unitaryCartanCoeffSymbol i k))
    (∃ (f' : A → ℂ) (hf' : ContDiffOn ℝ ∞ f' U),
      (∀ (g : G) Z, f' (unitaryLieMatrixConjugation g Z) = f' Z) ∧
      B a = ofFun (hf'.contDiffAt (hU.mem_nhds hY))) ∧
      C (unitaryWeightedCartanGerm η a) = unitaryWeightedCartanGerm η (B a) := by
  let Y := torusAngleMap ι n η
  have hN := hU.mem_nhds hY
  dsimp only
  induction j generalizing f with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    let M : A → ℂ := unitaryLieCharpolyCoeff i k * f
    have hM : ContDiffOn ℝ ∞ M U :=
      (contDiff_unitaryLieCharpolyCoeff i k).contDiffOn.mul hf
    have hiM (g : G) (Z : A) : M (unitaryLieMatrixConjugation g Z) = M Z := by
      simp only [M, Pi.mul_apply, unitaryLieCharpolyCoeff_conj, hinv]
    exact ⟨⟨_, hM, hiM, unitaryLieCharpolyMultiplierGerm_ofFun i k (hf.contDiffAt hN)⟩,
      coordinateGermMultiplication_unitaryWeightedCartanGerm η i k _⟩
  | succ j ih =>
    have hLf := contDiffOn_traceLaplacian (p := p) hU hf
    have hiLf := unitaryLieTraceLaplacian_conj hinv
    obtain ⟨⟨r, hr, hir, hre⟩, hCr⟩ := ih hf hinv
    obtain ⟨⟨s, hs, his, hse⟩, hCs⟩ := ih hLf hiLf
    have hLr := contDiffOn_traceLaplacian (p := p) hU hr
    have hnew := hLr.sub hs
    have hinew (g : G) (Z : A) :
        (unitaryLieTraceLaplacian p r - s) (unitaryLieMatrixConjugation g Z) =
          (unitaryLieTraceLaplacian p r - s) Z := by
      simp only [Pi.sub_apply, unitaryLieTraceLaplacian_conj hir, his]
    refine ⟨⟨_, hnew, hinew, ?_⟩, ?_⟩
    · simp only [pow_succ', Module.End.mul_apply, associativeCommutator_apply,
        LinearMap.sub_apply, hre, unitaryLieTraceLaplacianGerm_ofFun, hse]
      exact (SmoothComplexGerm.ofFun_sub (hLr.contDiffAt hN) (hs.contDiffAt hN)).symm
    · simp only [pow_succ', Module.End.mul_apply, associativeCommutator_apply, LinearMap.sub_apply]
      rw [hCr, hre, coordinateGermLaplacian_unitaryWeightedCartanGerm hU hr hir hη hY,
        coordinateGermLaplacian_unitaryWeightedCartanGerm hU hf hinv hη hY]
      simp only [unitaryLieTraceLaplacianGerm_ofFun, hCs, hse, map_sub]

/-- The trace-parameter cutoff restricted to the diagonal and multiplied
by the angular Vandermonde. -/
def unitaryWeightedCutoffTrace (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) (cutoff : ScalarTests) : Angles → ℂ :=
  unitaryWeightedCartanRestriction (unitaryLieChamberCutoffTraceFunction μ w cutoff)

theorem contDiffAt_unitaryWeightedCutoffTrace
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (cutoff : ScalarTests) {η : Angles}
    (hY : torusAngleMap ι n η ∈ unitaryLiePositiveTraceParameters p) :
    ContDiffAt ℝ ∞ (unitaryWeightedCutoffTrace μ w cutoff) η :=
  contDiffAt_unitaryWeightedCartanRestriction
    ((contDiffOn_unitaryLieChamberCutoffTraceFunction μ w hw hθ cutoff).contDiffAt
      ((isOpen_unitaryLiePositiveTraceParameters p).mem_nhds hY))

/-- Every nonleading Cartan characteristic symbol annihilates the weighted
chamber cutoff at regular diagonal parameters in the open positive set,
provided the source chamber contains a positive angle. -/
theorem eval_unitaryWeightedCutoffTrace_cartanCoeff_eq_zero
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (cutoff : ScalarTests) {η : Angles} (hη : ∀ i, Injective fun k => η (i, k))
    (hY : torusAngleMap ι n η ∈ unitaryLiePositiveTraceParameters p) (i : ι) (k : Fin n) :
    eval η (coordinateGermDifferential η (unitaryCartanCoeffSymbol i k)
      (ofFun (contDiffAt_unitaryWeightedCutoffTrace μ w hw hθ cutoff hY))) = 0 := by
  have hU := isOpen_unitaryLiePositiveTraceParameters (n := n) p
  have hs := contDiffOn_unitaryLieChamberCutoffTraceFunction μ w hw hθ cutoff
  have hinv := unitaryLieChamberCutoffTraceFunction_conj μ w hw hθ cutoff
  have h := (commutator_unitaryWeightedCartanGerm hU hη hY i k (n - (k : ℕ)) hs hinv).2
  rw [commutator_cartanCoeffSymbol η i k k.isLt.le, LinearMap.smul_apply,
    unitaryWeightedCartanGerm_ofFun] at h
  have he := congrArg (SmoothComplexGerm.eval η) h
  rw [Algebra.smul_def, map_mul, eval_unitaryWeightedCartanGerm,
    eval_unitaryLieCharpolyCommutator_cutoffTrace_eq_zero μ w hw hθ cutoff _ hY i k,
    mul_zero] at he
  change (((n - (k : ℕ))! : ℂ) * 2 ^ (n - (k : ℕ))) * _ = 0 at he
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (pow_ne_zero _ (by norm_num)))

end

end Langlands.RealReductive
