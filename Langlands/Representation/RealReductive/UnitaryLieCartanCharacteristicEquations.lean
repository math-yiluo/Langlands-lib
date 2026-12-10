import Langlands.Analysis.CoordinateGermJetEvaluation
import Langlands.Representation.RealReductive.UnitaryCartanTriangularRelations
import Langlands.Representation.RealReductive.UnitaryLieCutoffCartanEquations

/-!
# Characteristic ideals for the weighted cutoff and the Vandermonde
-/

open Filter Function Langlands.Analysis Langlands.Shimura MeasureTheory MeasureTheory.Measure Set
open scoped Classical ContDiff Distributions Matrix.Norms.Operator Nat Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

open SmoothComplexGerm (eval ofFun)
open private contDiff_lieVandermonde from
  Langlands.Representation.RealReductive.UnitaryLieWeightedQuadraticRadial
open private commutator_cartanCoeffSymbol from
  Langlands.Representation.RealReductive.UnitaryLieHigherRadial
open private commutator_unitaryWeightedCartanGerm from
  Langlands.Representation.RealReductive.UnitaryLieCutoffCartanEquations
open private eval_unitaryLieCharpolyCommutator from
  Langlands.Representation.RealReductive.UnitaryLieChamberCutoffTraceEquations

theorem isOpen_unitaryLieRegularAngles : IsOpen (unitaryLieRegularAngles (ι := ι) (n := n)) := by
  have h : unitaryLieRegularAngles (ι := ι) (n := n) =
      {η : Angles | unitaryLieVandermonde η ≠ 0} :=
    Set.ext mem_unitaryLieRegularAngles_iff_vandermonde_ne_zero
  rw [h]
  exact isOpen_ne_fun contDiff_lieVandermonde.continuous continuous_const

/-- Regular angles whose imaginary diagonals give positive trace parameters. -/
def unitaryLieRegularPositiveTraceAngles (p : ι → ℕ) : Set Angles :=
  unitaryLieRegularAngles ∩ torusAngleMap ι n ⁻¹' unitaryLiePositiveTraceParameters p

theorem isOpen_unitaryLieRegularPositiveTraceAngles (p : ι → ℕ) :
    IsOpen (unitaryLieRegularPositiveTraceAngles (n := n) p) :=
  isOpen_unitaryLieRegularAngles.inter
    ((isOpen_unitaryLiePositiveTraceParameters p).preimage
      (torusAngleMap ι n).toContinuousLinearMap.continuous)

theorem contDiffOn_unitaryWeightedCutoffTrace
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (cutoff : ScalarTests) :
    ContDiffOn ℝ ∞ (unitaryWeightedCutoffTrace μ w cutoff) (unitaryLieRegularPositiveTraceAngles p) :=
  fun _ hη => (contDiffAt_unitaryWeightedCutoffTrace μ w hw hθ cutoff hη.2).contDiffWithinAt

/-- The characteristic ideal annihilates the weighted cutoff germ at
    every regular positive trace parameter. -/
theorem unitaryCartanCharacteristicIdeal_le_cutoffAnnihilator
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (cutoff : ScalarTests) {η : Angles} (hη : η ∈ unitaryLieRegularPositiveTraceAngles p) :
    unitaryCartanCharacteristicIdeal ι n ≤ coordinateGermAnnihilator η
      (ofFun (contDiffAt_unitaryWeightedCutoffTrace μ w hw hθ cutoff hη.2)) := by
  refine span_le_coordinateGermAnnihilator_of_eval_eq_zero _
    (isOpen_unitaryLieRegularPositiveTraceAngles p)
    (contDiffOn_unitaryWeightedCutoffTrace μ w hw hθ cutoff) ?_ hη
  rintro _ ⟨⟨i, k⟩, rfl⟩ ξ hξ
  exact eval_unitaryWeightedCutoffTrace_cartanCoeff_eq_zero μ w hw hθ cutoff hξ.1 hξ.2 i k

private theorem eval_unitaryLieVandermonde_cartanCoeff_eq_zero {η : Angles}
    (hη : η ∈ unitaryLieRegularAngles) (i : ι) (k : Fin n) :
    eval η (coordinateGermDifferential η (unitaryCartanCoeffSymbol i k)
      (ofFun contDiff_lieVandermonde.contDiffAt)) = 0 := by
  let Y := torusAngleMap ι n η
  let p₀ : ι → ℕ := fun _ => 0
  let f : A → ℂ := fun _ => 1
  have hf : ContDiffOn ℝ ∞ f univ := contDiffOn_const
  have hinv (g : productUnitaryGroup ι n p₀) (Z : A) :
      f (unitaryLieMatrixConjugation g Z) = f Z := rfl
  have h := (commutator_unitaryWeightedCartanGerm isOpen_univ hη (mem_univ Y)
    i k (n - (k : ℕ)) hf hinv).2
  rw [commutator_cartanCoeffSymbol η i k k.isLt.le, LinearMap.smul_apply,
    unitaryWeightedCartanGerm_ofFun] at h
  have hg : ofFun (contDiffAt_unitaryWeightedCartanRestriction
      (hf.contDiffAt (isOpen_univ.mem_nhds (mem_univ Y)))) =
        ofFun (x := η) contDiff_lieVandermonde.contDiffAt :=
    (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
      (Eventually.of_forall fun _ => mul_one _)
  have hd : n - (k : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt k.isLt
  have hz : eval Y ((((associativeCommutator (R := ℂ)
      (unitaryLieTraceLaplacianGerm p₀ Y)) ^ (n - (k : ℕ)))
      (unitaryLieCharpolyMultiplierGerm Y i k)) (ofFun (hf.contDiffAt univ_mem))) = 0 := by
    rw [eval_unitaryLieCharpolyCommutator Y i k (hf.contDiffAt univ_mem)]
    simp [f, iteratedFDeriv_const_of_ne hd]
  have he := congrArg (SmoothComplexGerm.eval η) h
  rw [hg, Algebra.smul_def, map_mul, eval_unitaryWeightedCartanGerm, hz, mul_zero] at he
  change (((n - (k : ℕ))! : ℂ) * 2 ^ (n - (k : ℕ))) * _ = 0 at he
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (pow_ne_zero _ (by norm_num)))

/-- The characteristic ideal also annihilates the linear Vandermonde
    germ at every regular angle. -/
theorem unitaryCartanCharacteristicIdeal_le_vandermondeAnnihilator {η : Angles}
    (hη : η ∈ unitaryLieRegularAngles) :
    unitaryCartanCharacteristicIdeal ι n ≤ coordinateGermAnnihilator η
      (ofFun contDiff_lieVandermonde.contDiffAt) := by
  refine span_le_coordinateGermAnnihilator_of_eval_eq_zero _
    isOpen_unitaryLieRegularAngles contDiff_lieVandermonde.contDiffOn ?_ hη
  rintro _ ⟨⟨i, k⟩, rfl⟩ ξ hξ
  exact eval_unitaryLieVandermonde_cartanCoeff_eq_zero hξ i k

end

end Langlands.RealReductive
