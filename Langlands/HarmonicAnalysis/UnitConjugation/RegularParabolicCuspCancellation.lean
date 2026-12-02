import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicFourier
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitChange

/-! # Cusp cancellation on large upper-corner truncations -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Filter Function MeasureTheory Metric Set _root_.Topology

universe u v

variable (F : Type u) [NontriviallyNormedField F] [ProperSpace F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

omit [ProperSpace F] [FiniteDimensional F A] in
private theorem norm_sub_upperCornerAdjoint_le (y x : Levi) (z : Upper) :
    ‖upperCornerAdjoint F y z - upperCornerAdjoint F x z‖ ≤ 2 * ‖y - x‖ * ‖z‖ := by
  change ‖(upperCornerAdjoint F y z : A) - (upperCornerAdjoint F x z : A)‖ ≤
    2 * ‖(y : A) - (x : A)‖ * ‖(z : A)‖
  rw [upperCornerAdjoint_apply, upperCornerAdjoint_apply]
  have heq : (y : A) * (z : A) - (z : A) * (y : A) -
      ((x : A) * (z : A) - (z : A) * (x : A)) =
      ((y : A) - (x : A)) * (z : A) - (z : A) * ((y : A) - (x : A)) := by noncomm_ring
  rw [heq]
  calc
    _ ≤ ‖((y : A) - (x : A)) * (z : A)‖ + ‖(z : A) * ((y : A) - (x : A))‖ := norm_sub_le _ _
    _ ≤ ‖(y : A) - (x : A)‖ * ‖(z : A)‖ + ‖(z : A)‖ * ‖(y : A) - (x : A)‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

private theorem exists_uniform_lower_adjoint_near (he : IsIdempotentElem e)
    (x : Levi) (hx : (x : A) ∈ regularSet F A) :
    ∃ U : Set Levi, U ∈ 𝓝 x ∧ ∃ c : ℝ, 0 < c ∧
      ∀ y ∈ U, ∀ z : Upper, ‖z‖ ≤ c * ‖upperCornerAdjoint F y z‖ := by
  let E := (LinearEquiv.ofBijective (upperCornerAdjoint F x)
    (upperCornerAdjoint_bijective_of_mem_regularSet F he x hx)).toContinuousLinearEquiv
  let B := ‖E.symm.toContinuousLinearMap‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let U := ball x (1 / (4 * B))
  refine ⟨U, ball_mem_nhds _ (by positivity), 2 * B, by positivity, ?_⟩
  intro y hy z
  have hy' : ‖y - x‖ < 1 / (4 * B) := by simpa only [U, mem_ball, dist_eq_norm] using hy
  have hD : B * (2 * ‖y - x‖) ≤ (1 / 2 : ℝ) := by
    have h := (lt_div_iff₀ (show 0 < 4 * B by positivity)).mp hy'
    linarith [show ‖y - x‖ * (4 * B) = 2 * (B * (2 * ‖y - x‖)) by ring]
  have hInv : ‖z‖ ≤ B * ‖upperCornerAdjoint F x z‖ := by
    have h := E.symm.toContinuousLinearMap.le_opNorm (E z)
    rw [show E.symm.toContinuousLinearMap (E z) = z from E.symm_apply_apply z] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hsum : ‖upperCornerAdjoint F x z‖ ≤ ‖upperCornerAdjoint F y z‖ +
      2 * ‖y - x‖ * ‖z‖ := by
    calc
      _ = ‖upperCornerAdjoint F y z + (upperCornerAdjoint F x z - upperCornerAdjoint F y z)‖ := by
        congr 1
        abel
      _ ≤ ‖upperCornerAdjoint F y z‖ + ‖upperCornerAdjoint F y z - upperCornerAdjoint F x z‖ := by
        rw [← norm_neg (upperCornerAdjoint F y z - upperCornerAdjoint F x z), neg_sub]
        exact norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl (norm_sub_upperCornerAdjoint_le F y x z)
  have h := hInv.trans (mul_le_mul_of_nonneg_left hsum hB.le)
  have h' := mul_le_mul_of_nonneg_right hD (norm_nonneg z)
  nlinarith only [h, h']

private theorem exists_uniform_lower_adjoint (he : IsIdempotentElem e)
    (K : Set Levi) (hK : IsCompact K) (hreg : ∀ x ∈ K, (x : A) ∈ regularSet F A) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ z : Upper, ‖z‖ ≤ c * ‖upperCornerAdjoint F y z‖ := by
  classical
  choose U hU c hc hle using fun x : K => exists_uniform_lower_adjoint_near F he x.val (hreg _ x.property)
  obtain ⟨I, hI⟩ := hK.elim_nhds_subcover' (fun x hx => U ⟨x, hx⟩) (fun x hx => hU ⟨x, hx⟩)
  let C := 1 + ∑ i ∈ I, c i
  have hsum : 0 ≤ ∑ i ∈ I, c i := Finset.sum_nonneg fun i _ => (hc i).le
  refine ⟨C, by dsimp [C]; linarith, fun y hy z => ?_⟩
  obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (hI hy)
  have hiC : c i ≤ C := (Finset.single_le_sum (fun j _ => (hc j).le) hi).trans
    (le_add_of_nonneg_left zero_le_one)
  exact (hle i y hiy z).trans (mul_le_mul_of_nonneg_right hiC (norm_nonneg _))

variable [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]

/-- Uniformly on compact regular Levi sets, the upper-corner orbital integral of a
cuspidal test vanishes on any truncation containing one fixed ball. -/
def RegularParabolicCuspCancellationStatement (F : Type u) [NontriviallyNormedField F]
    [ProperSpace F] {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    (e : A) [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A] : Prop :=
  ∀ (he : IsIdempotentElem e) (μ : Measure (offDiagonalCorner F e)) [μ.IsAddHaarMeasure]
    (h : SchwartzBruhat A), parabolicConstantTerm F he μ h = 0 →
    ∀ K : Set (Subalgebra.centralizer F ({e} : Set A)), IsCompact K →
      (∀ y ∈ K, (y : A) ∈ regularSet F A) → ∃ R : ℝ, 0 < R ∧
        ∀ y ∈ K, ∀ S : Set (offDiagonalCorner F e), closedBall 0 R ⊆ S →
          (∫ z in S, h ((((upperCornerUnit F he z)⁻¹ : Aˣ) : A) * (y : A) *
            (upperCornerUnit F he z : A)) ∂μ) = 0

theorem regularParabolicCuspCancellation : RegularParabolicCuspCancellationStatement F e := by
  intro he μ _ h hh K hK hreg
  have : ProperSpace Upper := FiniteDimensional.proper F Upper
  obtain ⟨c, hc, hLower⟩ := exists_uniform_lower_adjoint F he K hK hreg
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  obtain ⟨a, ha⟩ := h.hasCompactSupport.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let R := c * (|a| + |b|) + 1
  refine ⟨R, by dsimp [R]; positivity, fun y hy S hS => ?_⟩
  let f (z : Upper) := h ((((upperCornerUnit F he z)⁻¹ : Aˣ) : A) * (y : A) *
    (upperCornerUnit F he z : A))
  have hZero (z : Upper) (hz : z ∉ S) : f z = 0 := by
    by_contra H
    have hmem : (y : A) + (upperCornerAdjoint F y z : A) ∈ tsupport (h : A → ℂ) := by
      apply subset_tsupport
      change h ((y : A) + (upperCornerAdjoint F y z : A)) ≠ 0
      simpa only [f, upperCornerUnit_inv_conj, upperCornerAdjoint_apply] using H
    have hnorm : ‖upperCornerAdjoint F y z‖ ≤ |a| + |b| := by
      change ‖(upperCornerAdjoint F y z : A)‖ ≤ _
      calc
        _ = ‖((y : A) + (upperCornerAdjoint F y z : A)) - (y : A)‖ := by simp
        _ ≤ ‖(y : A) + (upperCornerAdjoint F y z : A)‖ + ‖(y : A)‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add ((ha _ hmem).trans (le_abs_self _)) ((hb y hy).trans (le_abs_self _))
    apply hz (hS ?_)
    rw [mem_closedBall_zero_iff]
    exact ((hLower y hy z).trans (mul_le_mul_of_nonneg_left hnorm hc.le)).trans
      (le_add_of_nonneg_right zero_le_one)
  change (∫ z in S, f z ∂μ) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
  obtain ⟨ν, hν, hChange⟩ := idempotentParabolicOrbitChange F e he y (hreg y hy) μ
  have hEq := (hChange (1 : Leviˣ)).2 (h : A → ℂ) h.continuous.measurable
  simp only [inv_one, Units.val_one, one_mul, mul_one] at hEq
  rw [show (∫ z, f z ∂μ) = ∫ z : Upper, h ((y : A) + (z : A)) ∂ν from hEq]
  have hz := congrArg (fun g : SchwartzBruhat Levi => g y) hh
  rw [parabolicConstantTerm_apply] at hz
  change (∫ z : Upper, h ((y : A) + (z : A)) ∂μ) = 0 at hz
  rw [Measure.isAddLeftInvariant_eq_smul ν μ, integral_smul_nnreal_measure, hz, smul_zero]

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
