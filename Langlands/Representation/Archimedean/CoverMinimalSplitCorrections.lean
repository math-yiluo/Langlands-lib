import Langlands.Analysis.SuccessiveLinearCorrections
import Langlands.Representation.Archimedean.CoverInducedCompactSeminormTopology
import Langlands.Representation.Archimedean.CoverMinimalHolomorphicSplit

/-! # Successive split corrections in the lifted compact picture -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair.CoverMinimalHolomorphicSplitData

open Langlands.Analysis Langlands.Archimedean Set Filter _root_.Topology
  MeasureTheory MeasureTheory.Measure

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (σ : P.coverM p →* (V →L[ℂ] V))
  [LocallyCompactSpace (P.coverContractingParabolic p)]
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (P.CoverCompactQuotient p)] [MeasurableSpace P.oppositePair.nilradicalLieSpace]
  [CompactSpace (R.coverMaximalCompact p)] (κ : Measure (R.coverMaximalCompact p))
  [IsHaarMeasure κ] [Measure.IsMulRightInvariant κ]
  {d : ℕ} (b : Module.Basis (Fin d) ℝ R.realKAlgebra)
  {Q : Set P.ComplexDual} (D : P.CoverMinimalHolomorphicSplitData p hp hP σ κ b Q)

local notation "S" => P.compactSmooth p σ
local notation "ι" => P.compactSmoothToContinuousMap p σ
local notation "q" => P.compactSmoothLeftSeminorm p σ hp b
local notation "T" => fun (ν : P.ComplexDual) (n : ℕ) =>
  P.coverSplitApproximateIdentity p hp hP κ (D.inducedGenerator ν) D.seed D.power (n : ℝ)
local notation "Ts" => fun (ν : P.ComplexDual) (n : ℕ) =>
  P.coverSplitSmoothApproximateIdentity p hp hP κ (D.inducedGenerator ν) D.seed D.power (n : ℝ)

/-- The remainder after the first `n` split corrections of a smooth compact section. -/
def residual (ν : P.ComplexDual) (n : ℕ) : S →ₗ[ℂ] S :=
  successiveCorrectionResidual (fun j => LinearMap.id - Ts ν j) n

local notation "Res" => residual P p hp hP σ κ b D

@[simp] theorem residual_zero (ν : P.ComplexDual) (u : S) : Res ν 0 u = u := rfl

@[simp] theorem toContinuousMap_residual_succ (ν : P.ComplexDual) (n : ℕ) (u : S) :
    ι (Res ν (n + 1) u) = ι (Res ν n u) - T ν n (ι (Res ν n u)) := by
  change ι (Res ν n u - Ts ν n (Res ν n u)) = _
  simp

omit [LocallyCompactSpace (P.coverContractingParabolic p)] [LocallyCompactSpace E]
  [T2Space E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (P.CoverCompactQuotient p)] [MeasurableSpace P.oppositePair.nilradicalLieSpace] in
private theorem seminorm_zero (u : S) : q 0 u = ‖ι u‖ := by
  rw [P.compactSmoothLeftSeminorm_apply p σ hp]
  simp only [compactBasisWords, Finset.sum_singleton, List.map_nil]
  rfl

/-- The residual in supremum norm decays at any prescribed geometric rate,
at the cost of a higher left seminorm of the input. -/
theorem exists_norm_residual_le {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ ν ∈ D.neighborhood, ∀ n u,
      ‖ι (Res ν n u)‖ ≤ C * a ^ n * q k u := by
  let A (ν : D.neighborhood) (n : ℕ) : S →ₗ[ℂ] S := LinearMap.id - Ts ν.val n
  have hbounded (ν : D.neighborhood) (m n : ℕ) (u : S) :
      q m (A ν n u) ≤ (1 + D.operatorBound) * q m u := by
    change q m (u - Ts ν.val n u) ≤ _
    calc
      _ ≤ q m u + q m (Ts ν.val n u) := map_sub_le_add _ _ _
      _ ≤ q m u + D.operatorBound * q m u :=
        add_le_add_right (D.smooth_bounds ν ν.property n (Nat.cast_nonneg n) m u).1 _
      _ = _ := by ring
  have hsmall (ν : D.neighborhood) (m n : ℕ) (u : S) :
      q m (A ν n u) ≤ D.errorBound * Real.exp (-D.decay) ^ n * q (m + 1) u := by
    change q m (u - Ts ν.val n u) ≤ _
    rw [← neg_sub (Ts ν.val n u) u, map_neg_eq_map]
    have hexp : Real.exp (-(n : ℝ) * D.decay) = Real.exp (-D.decay) ^ n := by
      rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
    simpa only [hexp] using (D.smooth_bounds ν ν.property n (Nat.cast_nonneg n) m u).2
  obtain ⟨k, C, hC, hbound⟩ := exists_successiveCorrectionResidual_le q
    (P.compactSmoothLeftSeminorm_mono p σ hp b) A
    (le_add_of_nonneg_right D.operatorBound_nonneg) (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr D.decay_pos))
    (fun _ => D.errorBound) (fun _ => D.errorBound_nonneg) hbounded hsmall 0 ha ha₁
  refine ⟨k, C, hC, fun ν hν n u => ?_⟩
  rw [← seminorm_zero P p hp σ b]
  exact hbound ⟨ν, hν⟩ n u

section Holomorphy

variable [Measure.IsInvInvariant κ]

/-- At fixed input, each residual in the supremum topology is holomorphic
on the interior of the compact parameter neighborhood. -/
theorem differentiableOn_residual (n : ℕ) (u : S) :
    DifferentiableOn ℂ (fun ν : P.ComplexDual => ι (Res ν n u)) (interior D.neighborhood) := by
  induction n with
  | zero => simpa only [residual_zero] using differentiableOn_const (c := ι u)
  | succ n ih =>
    simp only [toContinuousMap_residual_succ]
    exact ih.sub ((differentiableOn_split P p hp hP σ κ b D n).clm_apply ih)

local notation "X" => P.ComplexDual × InducedFamilyCompactPicture p P σ
local notation "j" => inducedFamilyToCompactSmooth p hp P σ

set_option synthInstance.maxHeartbeats 120000 in
/-- The residual depends jointly continuously on the parameter and the smooth input. -/
theorem continuousOn_residual (n : ℕ) :
    ContinuousOn (fun x : X => ι (Res x.1 n (j x.2))) (interior D.neighborhood ×ˢ univ) := by
  induction n with
  | zero =>
    simp only [residual_zero]
    exact ((continuous_inducedFamilyCompactLeftWord p hp P σ []).comp continuous_snd).continuousOn
  | succ n ih =>
    have hT : ContinuousOn (fun x : X => T x.1 n) (interior D.neighborhood ×ˢ univ) :=
      (differentiableOn_split P p hp hP σ κ b D n).continuousOn.comp
        continuous_fst.continuousOn (fun _ hx => hx.1)
    simp only [toContinuousMap_residual_succ]
    exact ih.sub (hT.clm_apply ih)

end Holomorphy

/-- Applying the split identities to consecutive residuals recovers the input
by an absolutely convergent sum in the compact supremum norm. -/
theorem hasSum_split_residual {ν : P.ComplexDual} (hν : ν ∈ D.neighborhood) (u : S) :
    HasSum (fun n => T ν n (ι (Res ν n u))) (ι u) := by
  obtain ⟨k, C, hC, hbound⟩ := exists_norm_residual_le P p hp hP σ κ b D
    (a := 1 / 2) (by norm_num) (by norm_num)
  have hgeometric := summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
  have hsum : Summable (fun n => ‖T ν n (ι (Res ν n u))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (hgeometric.mul_left (D.operatorBound * C * q k u))
    intro n
    rw [← P.compactSmoothToContinuousMap_coverSplitSmoothApproximateIdentity p hp hP κ,
      ← seminorm_zero P p hp σ b]
    calc
      _ ≤ D.operatorBound * q 0 (Res ν n u) :=
        (D.smooth_bounds ν hν n (Nat.cast_nonneg n) 0 (Res ν n u)).1
      _ ≤ D.operatorBound * (C * (1 / 2 : ℝ) ^ n * q k u) := by
        rw [seminorm_zero P p hp σ b]
        exact mul_le_mul_of_nonneg_left (hbound ν hν n u) D.operatorBound_nonneg
      _ = _ := by ring
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  have hr : Tendsto (fun n => ι (Res ν n u)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => hbound ν hν n u)
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        |>.const_mul C).mul_const (q k u))
  have hsum' (n : ℕ) : ∑ i ∈ Finset.range n, T ν i (ι (Res ν i u)) = ι u - ι (Res ν n u) := by
    let A (i : ℕ) := (LinearMap.id : S →ₗ[ℂ] S) - Ts ν i
    rw [← map_sub, ← show ∑ i ∈ Finset.range n,
      ((LinearMap.id : S →ₗ[ℂ] S) - A i) (Res ν i u) = u - Res ν n u from
      sum_successiveCorrections A u n, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change T ν i (ι (Res ν i u)) = ι (Res ν i u - (Res ν i u - Ts ν i (Res ν i u)))
    simp
  simpa only [hsum', sub_zero] using (tendsto_const_nhds (x := ι u)).sub hr

end Langlands.RealReductive.ParabolicPair.CoverMinimalHolomorphicSplitData
