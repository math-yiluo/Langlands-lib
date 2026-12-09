import Langlands.Analysis.TraceClassFiniteRankApproximation
import Langlands.Representation.Archimedean.CompactPolynomialConcentration
import Langlands.Representation.Archimedean.CompactTestApproximationPower
import Langlands.Representation.Archimedean.HarishChandraCompactPolynomialMultiplicity
import Langlands.Representation.Archimedean.HarishChandraCompactTypeApproximationTrace
import Langlands.Representation.Unitary.CompactIsometricAverage

/-! # Trace class for the integrated action of smooth tests -/

open Function Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.CompactRepresentativeWeights Langlands.FiniteVectors MeasureTheory Set
open scoped ContDiff Manifold Pointwise Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  [CompactSpace K]
  (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

local notation "Test" => ManifoldTestFunction I G

/-- Subtract the iterated averaging remainder from the original test. -/
noncomputable def compactAverageTestApproximation (a : C(K, ℂ)) (s : ℕ) : Module.End ℂ Test :=
  1 - (1 - compactLeftAverageTestOp I ν a) ^ s

private theorem range_one_sub_one_sub_pow_mul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A T : V →L[ℂ] V) (s : ℕ) :
    ((1 - (1 - A) ^ s) * T).toLinearMap.range ≤ A.toLinearMap.range := by
  rintro _ ⟨v, rfl⟩
  change (1 - (1 - A) ^ s) (T v) ∈ A.toLinearMap.range
  generalize T v = x
  induction s with
  | zero =>
    rw [pow_zero, sub_self, zero_apply]
    exact A.toLinearMap.range.zero_mem
  | succ s ih =>
    have h : 1 - (1 - A) ^ (s + 1) = (1 - (1 - A) ^ s) + A * (1 - A) ^ s := by
      rw [pow_succ', sub_mul, one_mul]
      abel
    rw [h, add_apply]
    exact A.toLinearMap.range.add_mem ih ⟨((1 - A) ^ s) x, rfl⟩

namespace IrreducibleUnitaryHilbertRepresentation

variable (π : IrreducibleUnitaryHilbertRepresentation G K) (μ : Measure G) [μ.IsHaarMeasure]

local notation "j" => (ContinuousMap.mk Subtype.val continuous_subtype_val : C(K, G))
local notation "Wavg" => compactWeightedOrbit ν π.action π.continuous_action j

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [LieGroup I ∞ G] [ν.IsHaarMeasure] [μ.IsHaarMeasure] in
private theorem compactWeightedOrbit_range_smul_le (c : ℂ) (w : C(K, ℂ)) :
    (Wavg (c • w)).toLinearMap.range ≤ (Wavg w).toLinearMap.range := by
  rintro _ ⟨v, rfl⟩
  refine ⟨c • v, ?_⟩
  change Wavg w (c • v) = Wavg (c • w) v
  rw [map_smul, compactWeightedOrbit_apply, compactWeightedOrbit_apply]
  change c • (∫ k : K, w k • π.action (k : G) v ∂ν) =
    ∫ k : K, (c * w k) • π.action (k : G) v ∂ν
  simp only [mul_smul, integral_smul]

set_option maxHeartbeats 1200000 in
include I ν μ in
private theorem exists_polynomialRank_weightPow [Finite (ConnectedComponents G)]
    (w : C(K, ℂ)) (hw : w ∈ (letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
      finiteWeights (K := K))) :
    ∃ B d : ℕ, ∀ n : ℕ,
      FiniteDimensional ℂ (Wavg (w ^ n)).toLinearMap.range ∧
        Module.finrank ℂ (Wavg (w ^ n)).toLinearMap.range ≤ B * (n + 1) ^ d := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let X := Module.Dual ℂ (orbitSpan leftRegular w)
  let : FiniteDimensional ℂ (orbitSpan leftRegular w) := (mem_finiteWeights w).mp hw
  let : FiniteDimensional ℂ X := inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ (orbitSpan leftRegular w)))
  let b := Module.finBasis ℂ X
  let ρ := finiteWeightDualAction w
  have hρ := continuous_finiteWeightDualAction_coefficient w hw
  obtain ⟨x, l, hl⟩ := exists_coefficient_finiteWeightDualAction w
  let c : C(K, ℂ) := ⟨fun k ↦ l (ρ k x), hρ x l⟩
  have hcoeff : c = w := ContinuousMap.ext hl
  have hmul : HasPolynomialIntertwiningGrowth b ρ (normCompactRepresentation K π.action) :=
    π.hasPolynomialIntertwiningGrowth_restrictToCompact I ν μ b ρ hρ
  have h := exists_polynomialRank_compactWeightedOrbit_pow K ν π.action π.continuous_action b ρ hρ
    hmul x l
  change ∃ B d : ℕ, ∀ n : ℕ,
    FiniteDimensional ℂ (Wavg (c ^ n)).toLinearMap.range ∧
      Module.finrank ℂ (Wavg (c ^ n)).toLinearMap.range ≤ B * (n + 1) ^ d at h
  rwa [hcoeff] at h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [LieGroup I ∞ G] [ν.IsHaarMeasure] [μ.IsHaarMeasure] in
private theorem exists_polynomialRank_normalizedEvenPower (w : C(K, ℂ))
    (hPow : ∃ B d : ℕ, ∀ n : ℕ,
      FiniteDimensional ℂ (Wavg (w ^ n)).toLinearMap.range ∧
        Module.finrank ℂ (Wavg (w ^ n)).toLinearMap.range ≤ B * (n + 1) ^ d) :
    ∃ (B : ℝ) (d : ℕ), 0 ≤ B ∧ ∀ m : ℕ,
      let A := Wavg (normalizedEvenPower ν w ((m + 1) ^ 5))
      FiniteDimensional ℂ A.toLinearMap.range ∧
        (Module.finrank ℂ A.toLinearMap.range : ℝ) ≤ B * ((m : ℝ) + 1) ^ d := by
  obtain ⟨B, d, h⟩ := hPow
  refine ⟨(B : ℝ) * 3 ^ d, 5 * d, by positivity, fun m ↦ ?_⟩
  let n := (m + 1) ^ 5
  let A := Wavg (normalizedEvenPower ν w n)
  let P := Wavg (w ^ (2 * n))
  have hle : A.toLinearMap.range ≤ P.toLinearMap.range := by
    unfold A P normalizedEvenPower
    exact π.compactWeightedOrbit_range_smul_le ν _ _
  let : FiniteDimensional ℂ P.toLinearMap.range := (h (2 * n)).1
  refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
  have hnat := (Submodule.finrank_mono hle).trans (h (2 * n)).2
  have hreal : (Module.finrank ℂ A.toLinearMap.range : ℝ) ≤ (B : ℝ) * (2 * ((n : ℝ)) + 1) ^ d := by
    exact_mod_cast hnat
  have hnu : (n : ℝ) = ((m : ℝ) + 1) ^ 5 := by dsimp [n]; push_cast; rfl
  have hm : 1 ≤ ((m : ℝ) + 1) ^ 5 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg m))
  calc
    _ ≤ (B : ℝ) * (2 * (n : ℝ) + 1) ^ d := hreal
    _ ≤ (B : ℝ) * (3 * ((m : ℝ) + 1) ^ 5) ^ d := by
      rw [hnu]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = _ := by rw [mul_pow, pow_mul]; ring

omit [ν.IsHaarMeasure] in
private theorem integratedAction_remainder_pow (a : C(K, ℂ)) (s : ℕ) (f : Test) :
    π.integratedAction I μ (((1 - compactLeftAverageTestOp I ν a) ^ s) f) =
      (1 - Wavg a) ^ s * π.integratedAction I μ f := by
  induction s with
  | zero => simp only [pow_zero, Module.End.one_apply, one_mul]
  | succ s ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
    let p : Test := ((1 - compactLeftAverageTestOp I ν a) ^ s) f
    have h : π.integratedAction I μ (compactLeftAverageTestOp I ν a p) =
        Wavg a * π.integratedAction I μ p :=
      π.integratedAction_leftAverageManifoldTest I ν μ p a
    rw [← integratedActionLinear_apply, map_sub, integratedActionLinear_apply, integratedActionLinear_apply,
      h, ih, sub_mul, one_mul, ← mul_assoc, ← sub_mul]

include ν in
private theorem isTraceClass_integratedAction_of_compactHaarProbability
    [Finite (ConnectedComponents G)]
    (f : Test) : IsTraceClass (π.integratedAction I μ f) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨r, w, hr, hw, hprob, htail⟩ := exists_normalizedEvenPower_chartTail I K ν
  let a (m : ℕ) := normalizedEvenPower ν w ((m + 1) ^ 5)
  obtain ⟨B, d, hB, hRank⟩ := π.exists_polynomialRank_normalizedEvenPower ν w
    (π.exists_polynomialRank_weightPow I ν μ w hw)
  let s := d + 2
  obtain ⟨D, hD, htail₁⟩ := htail 1
  let C := (K : Set G) * tsupport (f : G → ℂ)
  have hC : IsCompact C := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)).mul
    f.hasCompactSupport
  have hf : tsupport (f : G → ℂ) ⊆ C := fun g hg ↦
    Set.mem_mul.mpr ⟨1, K.one_mem, g, hg, one_mul g⟩
  have hstable (k : K) {g : G} (hg : g ∈ C) : (k : G) * g ∈ C := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hg
    exact Set.mem_mul.mpr ⟨(k : G) * x, K.mul_mem k.property hx, y, hy, mul_assoc _ _ _⟩
  obtain ⟨J, hJ, herror⟩ := exists_compactLeftAverageTestOp_remainder_pow_bound I ν hC hstable a
    (fun n ↦ (hprob ((n + 1) ^ 5)).1) (fun n ↦ (hprob ((n + 1) ^ 5)).2) hr hD.le
    (fun n k hk ↦ by simpa only [pow_one] using htail₁ n k hk) s f hf
  let P (n : ℕ) := (((1 - compactLeftAverageTestOp I ν (a n)) ^ s) f : Test)
  let R (n : ℕ) := π.integratedAction I μ (compactAverageTestApproximation I ν (a n) s f)
  have hle (n : ℕ) : (R n).toLinearMap.range ≤ (Wavg (a n)).toLinearMap.range := by
    have he : R n = (1 - (1 - Wavg (a n)) ^ s) * π.integratedAction I μ f := by
      change π.integratedAction I μ (f - P n) = _
      rw [← integratedActionLinear_apply, map_sub, integratedActionLinear_apply, integratedActionLinear_apply,
        show π.integratedAction I μ (P n) = _ from π.integratedAction_remainder_pow I ν μ (a n) s f,
        sub_mul, one_mul]
    rw [he]
    exact range_one_sub_one_sub_pow_mul_le _ _ _
  have he (n : ℕ) : ‖π.integratedAction I μ f - R n‖ ≤ μ.real C * J / ((n : ℝ) + 1) ^ s := by
    let : IsFiniteMeasure (μ.restrict C) := ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
    have hP : tsupport (P n : G → ℂ) ⊆ C :=
      tsupport_compactLeftAverageTestOp_remainder_pow_subset I ν hC.isClosed hstable (a n) f hf s
    calc
      _ ≤ ∫ g, ‖(P n : G → ℂ) g‖ ∂μ := by
        change ‖π.integratedAction I μ f - π.integratedAction I μ (f - P n)‖ ≤ _
        simpa only [Submodule.coe_sub, Pi.sub_apply, sub_sub_cancel] using
          π.norm_integratedAction_sub_le I μ f (f - P n)
      _ = ∫ g in C, ‖(P n : G → ℂ) g‖ ∂μ := by
        rw [← setIntegral_univ]
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
        intro g hg
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hg.2 (hP h)), norm_zero]
      _ ≤ ∫ _ in C, J / ((n : ℝ) + 1) ^ s ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall (herror n))
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_div_assoc]
  refine traceClassFiniteRankApproximation π.Space (π.integratedAction I μ f) R d
    B (μ.real C * J) hB (by positivity) (fun n ↦ ?_) (fun n ↦ ?_) he
  · let : FiniteDimensional ℂ (Wavg (a n)).toLinearMap.range := (hRank n).1
    exact Submodule.finiteDimensional_of_le (hle n)
  · let : FiniteDimensional ℂ (Wavg (a n)).toLinearMap.range := (hRank n).1
    have hrank := Submodule.finrank_mono (hle n)
    have hcast : (Module.finrank ℂ (R n).toLinearMap.range : ℝ) ≤
        Module.finrank ℂ (Wavg (a n)).toLinearMap.range := by exact_mod_cast hrank
    exact hcast.trans (hRank n).2

/-- Smooth compactly supported tests act by trace-class operators on an
irreducible unitary representation admissible on a compact subgroup,
when the ambient Lie group has finitely many connected components. -/
theorem isTraceClass_integratedAction_of_finiteComponents [Finite (ConnectedComponents G)]
    (f : Test) : IsTraceClass (π.integratedAction I μ f) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact π.isTraceClass_integratedAction_of_compactHaarProbability I (compactProbabilityHaar K) μ f

end IrreducibleUnitaryHilbertRepresentation

end Langlands.Archimedean
