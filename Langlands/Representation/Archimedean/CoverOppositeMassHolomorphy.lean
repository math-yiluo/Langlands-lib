import Langlands.Representation.Archimedean.CoverMinimalSchwartzSplitGrowth
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Holomorphy of the opposite-chart mass and normalization -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Evaluation, as a real-linear map from split vectors to continuous
complex-linear functionals on the parameters. -/
def complexDualEvaluation : P.splitPart →L[ℝ] (P.ComplexDual →L[ℂ] ℂ) := by
  let e : P.splitPart →ₗ[ℝ] (P.ComplexDual →L[ℂ] ℂ) :=
    { toFun := P.complexDualEvalCLM
      map_add' := fun X Y => by
        ext ν
        exact ν.map_add X Y
      map_smul' := fun t X => by
        ext ν
        exact ν.map_smul t X }
  exact e.toContinuousLinearMap

@[simp] theorem complexDualEvaluation_apply (X : P.splitPart) (ν : P.ComplexDual) :
    P.complexDualEvaluation X ν = ν X := rfl

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  [LocallyCompactSpace (P.coverContractingParabolic p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace E] [BorelSpace E] (κ : Measure (R.coverMaximalCompact p))
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [CompactSpace (R.coverMaximalCompact p)]

local notation "K" => R.coverMaximalCompact p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "Λ" => P.coverOppositeModularMeasure p hp hP κ
local notation "ω" => P.coverOppositeCoordinateWeight p hp hP
local notation "X" => fun Y : W =>
  P.coverSplitCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra))
local notation "k" => fun Y : W =>
  P.coverCompactCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra))

set_option maxHeartbeats 600000 in
omit [CompleteSpace V] in
/-- On the interior of a compact parameter set, sufficiently high
localization powers give a holomorphic vector mass in the opposite chart. -/
theorem exists_differentiableOn_coverOppositeVectorMass [IsFiniteMeasure κ]
    {Q : Set P.ComplexDual} (hQ : IsCompact Q) :
    ∃ n₀ : ℕ, ∀ N ≥ n₀, ∀ seed : C(K, V),
      DifferentiableOn ℂ (fun ν => P.coverOppositeVectorMass p hp hP κ ν seed N) (interior Q) := by
  let τ (ν : P.ComplexDual) := -P.complexDualToRealCLM (P.normalizedSplitParameter ν)
  have hτ : Continuous τ :=
    (P.continuous_complexDualToRealCLM.comp (continuous_id.add continuous_const)).neg
  have hnorm : Continuous (fun ℓ : P.splitPart →L[ℝ] ℂ => ‖ℓ‖) :=
    @continuous_norm (P.splitPart →L[ℝ] ℂ) _
  obtain ⟨B, hB⟩ := hQ.bddAbove_image (hnorm.comp hτ).continuousOn
  obtain ⟨A, hA, m, hExp⟩ := P.exists_norm_exp_coverSplitCoordinate_opposite_le p hp hP B
  obtain ⟨C, hC, D, hD, hLog⟩ := P.exists_exp_norm_coverSplitCoordinate_le p hp hP
  obtain ⟨D', hD', hScale⟩ := P.exists_coverAlgebraicScale_coverExp_opposite_le p hp
  let d := Module.finrank ℝ 𝔸
  have hX (Y : W) : ‖X Y‖ ≤ (C * (D * D')) * (1 + ‖Y‖) ^ d := by
    have hExp := (le_add_of_nonneg_right (a := ‖X Y‖ / C) zero_le_one).trans
      (Real.add_one_le_exp (‖X Y‖ / C))
    have h := hExp.trans (hLog (R.coverExp p (Y : R.lieAlgebra)))
    apply (div_le_iff₀ hC).mp at h
    calc
      ‖X Y‖ ≤ (D * coverAlgebraicScale R p (R.coverExp p (Y : R.lieAlgebra))) * C := h
      _ ≤ (D * (D' * (1 + ‖Y‖) ^ d)) * C :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hScale Y) (zero_le_one.trans hD)) hC.le
      _ = _ := by ring
  obtain ⟨n₀, hInt⟩ :=
    P.exists_integrable_pow_mul_coverOppositeCoordinateWeight_pow_modular p hp hP κ (m + d)
  refine ⟨n₀, fun N hN seed => ?_⟩
  let e (Y : W) := -P.complexDualEvaluation (X Y)
  let ρ := ComplexDual.ofReal (P := P) P.rho
  let φ (ν : P.ComplexDual) (Y : W) := Complex.exp (e Y (ν + ρ))
  let w (Y : W) : V := ((ω Y : ℂ) ^ N) • seed (k Y)
  let f (ν : P.ComplexDual) (Y : W) : V := φ ν Y • w Y
  let f' (ν : P.ComplexDual) (Y : W) : P.ComplexDual →L[ℂ] V :=
    φ ν Y • (e Y).smulRight (w Y)
  let L := ‖P.complexDualEvaluation‖ * (C * (D * D'))
  let env (Y : W) := (1 + ‖Y‖) ^ (m + d) * ω Y ^ n₀
  have hf' (ν : P.ComplexDual) (Y : W) : HasFDerivAt (fun z => f z Y) (f' ν Y) ν := by
    have hlin : HasFDerivAt (fun z : P.ComplexDual => e Y (z + ρ)) (e Y) ν := by
      simpa only [map_add] using (e Y).hasFDerivAt.add_const (e Y ρ)
    convert hlin.cexp.smul_const (w Y) using 1
    ext z
    simp only [f', φ, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_smul, smul_eq_mul]
  have hExp' (ν : P.ComplexDual) (hν : ν ∈ Q) (Y : W) :
      ‖φ ν Y‖ ≤ A * (1 + ‖Y‖) ^ m := by
    have hτB : ‖τ ν‖ ≤ B := hB ⟨ν, hν, rfl⟩
    exact hExp (τ ν) hτB Y
  have he (Y : W) : ‖e Y‖ ≤ L * (1 + ‖Y‖) ^ d := by
    rw [show e Y = -P.complexDualEvaluation (X Y) from rfl, norm_neg]
    calc
      _ ≤ ‖P.complexDualEvaluation‖ * ‖X Y‖ := (P.complexDualEvaluation).le_opNorm _
      _ ≤ ‖P.complexDualEvaluation‖ * ((C * (D * D')) * (1 + ‖Y‖) ^ d) :=
        mul_le_mul_of_nonneg_left (hX Y) (norm_nonneg (P.complexDualEvaluation))
      _ = _ := (mul_assoc _ _ _).symm
  have hw (Y : W) : ‖w Y‖ ≤ ω Y ^ n₀ * ‖seed‖ := by
    have hω := P.coverOppositeCoordinateWeight_mem_Icc p hp hP Y
    simp only [w, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hω.1]
    exact mul_le_mul (pow_le_pow_of_le_one hω.1 hω.2 hN) (seed.norm_coe_le_norm _)
      (norm_nonneg _) (pow_nonneg hω.1 _)
  have hBound (ν : P.ComplexDual) (hν : ν ∈ Q) (Y : W) :
      ‖f ν Y‖ ≤ (A * ‖seed‖) * env Y := by
    have hbase : 1 ≤ 1 + ‖Y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hpow := pow_le_pow_right₀ hbase (Nat.le_add_right m d)
    have hω := (P.coverOppositeCoordinateWeight_mem_Icc p hp hP Y).1
    rw [show f ν Y = φ ν Y • w Y from rfl, norm_smul]
    calc
      _ ≤ (A * (1 + ‖Y‖) ^ (m + d)) * (ω Y ^ n₀ * ‖seed‖) :=
        mul_le_mul ((hExp' ν hν Y).trans (mul_le_mul_of_nonneg_left hpow
            (zero_le_one.trans hA))) (hw Y) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [env]; ring
  have hBound' (ν : P.ComplexDual) (hν : ν ∈ Q) (Y : W) :
      ‖f' ν Y‖ ≤ (A * L * ‖seed‖) * env Y := by
    have hω := (P.coverOppositeCoordinateWeight_mem_Icc p hp hP Y).1
    simp only [f', norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    calc
      _ ≤ (A * (1 + ‖Y‖) ^ m) * ((L * (1 + ‖Y‖) ^ d) * (ω Y ^ n₀ * ‖seed‖)) :=
        mul_le_mul (hExp' ν hν Y)
          (mul_le_mul (he Y) (hw Y) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by dsimp [env]; rw [pow_add]; ring
  have hn : Continuous (fun Y : W => R.coverExp p (Y : R.lieAlgebra)) :=
    (R.continuous_coverExp p hp).comp continuous_subtype_val
  have hXcont : Continuous X :=
    (continuous_fst.comp (continuous_snd.comp (P.coverKANHomeomorph p hp hP).symm.continuous)).comp hn
  have hecont : Continuous e := ((P.complexDualEvaluation).continuous.comp hXcont).neg
  have hwcont : Continuous w :=
    ((Complex.continuous_ofReal.comp (P.continuous_coverOppositeCoordinateWeight p hp hP)).pow N).smul
      (seed.continuous.comp ((P.continuous_coverCompactCoordinate p hp hP).comp hn))
  have hφcont (ν : P.ComplexDual) : Continuous (φ ν) :=
    Complex.continuous_exp.comp (hecont.clm_apply continuous_const)
  have hfcont (ν : P.ComplexDual) : Continuous (f ν) := (hφcont ν).smul hwcont
  have hf'cont (ν : P.ComplexDual) : Continuous (f' ν) :=
    (hφcont ν).smul
      (((ContinuousLinearMap.smulRightL ℂ P.ComplexDual V).continuous.comp hecont).clm_apply hwcont)
  intro ν hν
  have hνQ : ν ∈ Q := interior_subset hν
  have hi : Integrable (f ν) Λ :=
    (hInt.const_mul (A * ‖seed‖)).mono' (hfcont ν).aestronglyMeasurable
      (Eventually.of_forall (hBound ν hνQ))
  have hIntegral := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := Λ) (F := f) (F' := f')
    (mem_interior_iff_mem_nhds.mp hν) (Eventually.of_forall fun z => (hfcont z).aestronglyMeasurable)
    hi (hf'cont ν).aestronglyMeasurable (Eventually.of_forall fun Y z hz => hBound' z hz Y)
    (hInt.const_mul (A * L * ‖seed‖)) (Eventually.of_forall fun Y z _ => hf' z Y)
  exact (hIntegral.differentiableAt.const_smul
    (P.coverOppositePowerMass p hp hP κ N)⁻¹).differentiableWithinAt

variable [LocallyCompactSpace E]

omit [BorelSpace P.oppositePair.nilradicalLieSpace] [BorelSpace (P.CoverCompactQuotient p)]
  [BorelSpace E] [CompleteSpace V] [CompactSpace (R.coverMaximalCompact p)] in
/-- The inverse split normalization is holomorphic on an open set where
the vector mass is holomorphic and the compact Schur scalar is nonzero. -/
theorem differentiableOn_coverSplitAverageNormalization {U : Set P.ComplexDual}
    (seed : C(K, V)) (N : ℕ) (s : ℝ)
    (hMass : DifferentiableOn ℂ (fun ν => P.coverOppositeVectorMass p hp hP κ ν seed N) U)
    (hScalar : ∀ ν ∈ U, P.coverOppositeKernelScalar p hp hP κ ν seed N ≠ 0) :
    DifferentiableOn ℂ (fun ν => P.coverSplitAverageNormalization p hp hP κ ν seed N s) U := by
  have hPair : DifferentiableOn ℂ (fun ν => P.coverOppositeKernelScalar p hp hP κ ν seed N) U := by
    unfold coverOppositeKernelScalar
    have hInner : DifferentiableOn ℂ
        (fun ν => inner ℂ (seed 1) (P.coverOppositeVectorMass p hp hP κ ν seed N)) U :=
      (innerSL ℂ (seed 1)).differentiable.comp_differentiableOn hMass
    simpa only [div_eq_mul_inv] using hInner.mul_const ((Module.finrank ℂ V : ℂ)⁻¹)
  exact (hPair.inv hScalar).mul ((differentiableOn_const _).mul
    ((P.differentiable_coverSplitMatrixCoefficientScale p hp s).differentiableOn.inv
      (fun ν _ => P.coverSplitMatrixCoefficientScale_ne_zero p hp ν s)))

end Langlands.RealReductive.ParabolicPair
