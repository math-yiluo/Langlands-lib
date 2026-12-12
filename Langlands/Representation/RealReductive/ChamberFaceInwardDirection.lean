import Langlands.Representation.RealReductive.ChamberFaceRegularDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Inward complex lines through the closed part of a chamber face -/

noncomputable section

open Filter Langlands.Shimura Set
open scoped BigOperators Topology

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "Δ" => P.simpleRestrictedRoots

/-- In the logarithmic root coordinates the inward direction is minus one on
the complement and zero on the active set. -/
def chamberFaceInwardRootDirection (S : Set Δ) (j : Δ) : ℂ := by
  classical
  exact if j ∈ S then 0 else -1

@[simp]
theorem chamberFaceInwardRootDirection_apply_active {S : Set Δ} {j : Δ} (hj : j ∈ S) :
    P.chamberFaceInwardRootDirection S j = 0 := by
  simp [chamberFaceInwardRootDirection, hj]

@[simp]
theorem chamberFaceInwardRootDirection_apply_compl {S : Set Δ} {j : Δ} (hj : j ∉ S) :
    P.chamberFaceInwardRootDirection S j = -1 := by
  simp [chamberFaceInwardRootDirection, hj]

theorem norm_chamberFaceInwardRootDirection_le_one (S : Set Δ) :
    ‖P.chamberFaceInwardRootDirection S‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases hj : j ∈ S <;> simp [hj]

theorem radialRootLogarithm_add_smul_chamberFaceInwardRootDirection
    {S : Set Δ} (α : P.positiveRoots) (hα : ∀ j ∈ S, P.simpleRootMultiplicity α j = 0)
    (z : Δ → ℂ) (t : ℂ) :
    P.radialRootLogarithm α (z + t • P.chamberFaceInwardRootDirection S) =
      P.radialRootLogarithm α z - (∑ j, (P.simpleRootMultiplicity α j : ℂ)) * t := by
  simp only [radialRootLogarithm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, sub_eq_add_neg, Finset.sum_mul, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · simp [hj, hα j hj]
  · rw [P.chamberFaceInwardRootDirection_apply_compl hj]
    ring

private theorem totalMultiplicity_pos (α : P.positiveRoots) :
    0 < ∑ j, (P.simpleRootMultiplicity α j : ℝ) := by
  obtain ⟨j, hj⟩ := P.exists_simpleRootMultiplicity_ne_zero α
  have hj' : 0 < (P.simpleRootMultiplicity α j : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hj
  exact hj'.trans_le (Finset.single_le_sum (f := fun i => (P.simpleRootMultiplicity α i : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j))

private theorem radialRootLogarithm_ofReal (α : P.positiveRoots) (x : Δ → ℝ) :
    P.radialRootLogarithm α (fun j => (x j : ℂ)) =
      ((∑ j, (P.simpleRootMultiplicity α j : ℝ) * x j : ℝ) : ℂ) := by
  simp only [radialRootLogarithm, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]

private theorem radialRootLogarithm_ofReal_add_smul {S : Set Δ} (α : P.positiveRoots)
    (hα : ∀ j ∈ S, P.simpleRootMultiplicity α j = 0) (x : Δ → ℝ) (t : ℂ) :
    P.radialRootLogarithm α ((fun j => (x j : ℂ)) + t • P.chamberFaceInwardRootDirection S) =
      ((∑ j, (P.simpleRootMultiplicity α j : ℝ) * x j : ℝ) : ℂ) -
        ((∑ j, (P.simpleRootMultiplicity α j : ℝ) : ℝ) : ℂ) * t := by
  rw [P.radialRootLogarithm_add_smul_chamberFaceInwardRootDirection α hα,
    P.radialRootLogarithm_ofReal]
  simp only [Complex.ofReal_sum, Complex.ofReal_natCast]

private theorem radialRootDenominator_exp_ne_zero_of_small_im (α : P.positiveRoots) {z : Δ → ℂ}
    (him : 2 * |(P.radialRootLogarithm α z).im| < Real.pi)
    (hne : P.radialRootLogarithm α z ≠ 0) :
    1 - P.radialRootMonomial α (fun j => Complex.exp (z j)) ^ 2 ≠ 0 := by
  let w := P.radialRootLogarithm α z
  intro hz
  have hw : Complex.exp (2 * w) = 1 := by
    calc
      Complex.exp (2 * w) = Complex.exp w ^ (2 : ℕ) := Complex.exp_nat_mul w 2
      _ = 1 := by
        rw [← P.radialRootMonomial_exp α z]
        exact (sub_eq_zero.mp hz).symm
  have him' : ((2 : ℂ) * w).im = 2 * w.im := by simp [Complex.mul_im]
  have hlog := Complex.log_exp (x := 2 * w)
    (by rw [him']; linarith [neg_abs_le w.im])
    (by rw [him']; linarith [le_abs_self w.im])
  rw [hw, Complex.log_one] at hlog
  exact hne ((mul_eq_zero.mp hlog.symm).resolve_left (by norm_num))

private theorem shiftedRootLogarithm_small_im {S : Set Δ} (α : P.positiveRoots)
    (hα : ∀ j ∈ S, P.simpleRootMultiplicity α j = 0) (x : Δ → ℝ) {t : ℂ}
    (ht : 2 * P.chamberFaceDepth * ‖t‖ < Real.pi) :
    2 * |(P.radialRootLogarithm α
      ((fun j => (x j : ℂ)) + t • P.chamberFaceInwardRootDirection S)).im| < Real.pi := by
  let m : ℝ := ∑ j, (P.simpleRootMultiplicity α j : ℝ)
  have hm : 0 ≤ m := (P.totalMultiplicity_pos α).le
  have hmD : m ≤ P.chamberFaceDepth :=
    (P.sum_simpleRootMultiplicity_lt_chamberFaceDepth α).le
  rw [P.radialRootLogarithm_ofReal_add_smul α hα]
  change 2 * |((↑(∑ j, (P.simpleRootMultiplicity α j : ℝ) * x j) : ℂ) - (m : ℂ) * t).im| < _
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
    add_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hm]
  calc
    2 * (m * |t.im|) ≤ 2 * (P.chamberFaceDepth * ‖t‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hmD (Complex.abs_im_le_norm t) (abs_nonneg _) P.chamberFaceDepth_pos.le)
        zero_le_two
    _ < Real.pi := by rwa [← mul_assoc]

/-- A root supported on complementary coordinates has no singularity at a
small shift into the right half-plane or off the real axis. -/
theorem radialRootDenominator_exp_ne_zero_inward {S : Set Δ} (α : P.positiveRoots)
    (hα : ∀ j ∈ S, P.simpleRootMultiplicity α j = 0) {x : Δ → ℝ}
    (hx : ∀ j ∉ S, x j ≤ 0) {t : ℂ} (hsmall : 2 * P.chamberFaceDepth * ‖t‖ < Real.pi)
    (ht : 0 < t.re ∨ t.im ≠ 0) :
    1 - P.radialRootMonomial α
      (fun j => Complex.exp (((fun j => (x j : ℂ)) + t • P.chamberFaceInwardRootDirection S) j)) ^
        2 ≠ 0 := by
  refine P.radialRootDenominator_exp_ne_zero_of_small_im α
    (P.shiftedRootLogarithm_small_im α hα x hsmall) ?_
  rw [P.radialRootLogarithm_ofReal_add_smul α hα]
  let m : ℝ := ∑ j, (P.simpleRootMultiplicity α j : ℝ)
  have hm : 0 < m := P.totalMultiplicity_pos α
  let q : ℝ := ∑ j, (P.simpleRootMultiplicity α j : ℝ) * x j
  change (q : ℂ) - (m : ℂ) * t ≠ 0
  intro heq
  rcases ht with hpos | him
  · have hq : q ≤ 0 := Finset.sum_nonpos fun j _ => by
      by_cases hj : j ∈ S
      · simp [hα j hj]
      · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hx j hj)
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at hre
    exact (sub_neg_of_lt (hq.trans_lt (mul_pos hm hpos))).ne hre
  · have him' := congrArg Complex.im heq
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_sub, Complex.zero_im, neg_eq_zero] at him'
    exact him ((mul_eq_zero.mp him').resolve_left hm.ne')

/-- Every complementary root denominator is nonzero at all sufficiently small
nonzero shifts from a real point. -/
theorem eventually_radialRootDenominators_exp_ne_zero_inward_punctured
    {S : Set Δ} (x : Δ → ℝ) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ α : P.positiveRoots,
      (∀ j ∈ S, P.simpleRootMultiplicity α j = 0) →
        1 - P.radialRootMonomial α
          (fun j => Complex.exp
            (((fun j => (x j : ℂ)) + t • P.chamberFaceInwardRootDirection S) j)) ^ 2 ≠ 0 := by
  let : Fintype P.positiveRoots := P.positiveRoots_finite.fintype
  have hsmall : ∀ᶠ t : ℂ in 𝓝 0, 2 * P.chamberFaceDepth * ‖t‖ < Real.pi :=
    (isOpen_lt (continuous_const.mul (continuous_norm (E := ℂ))) continuous_const).mem_nhds
      (by simp [Real.pi_pos])
  refine Filter.eventually_all.mpr fun α => ?_
  by_cases hα : ∀ j ∈ S, P.simpleRootMultiplicity α j = 0
  · let m : ℝ := ∑ j, (P.simpleRootMultiplicity α j : ℝ)
    let q : ℝ := ∑ j, (P.simpleRootMultiplicity α j : ℝ) * x j
    have hne : ∀ᶠ t : ℂ in 𝓝[≠] 0, (q : ℂ) - (m : ℂ) * t ≠ 0 := by
      by_cases hq : q = 0
      · have hm : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (P.totalMultiplicity_pos α).ne'
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t ≠ 0 := ht
        simp [hq, hm, ht']
      · have hopen : IsOpen {t : ℂ | (q : ℂ) - (m : ℂ) * t ≠ 0} :=
          isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
        have h₀ : (0 : ℂ) ∈ {t : ℂ | (q : ℂ) - (m : ℂ) * t ≠ 0} := by
          simpa using hq
        exact nhdsWithin_le_nhds (hopen.mem_nhds h₀)
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, hne] with t ht htne
    intro _
    refine P.radialRootDenominator_exp_ne_zero_of_small_im α
      (P.shiftedRootLogarithm_small_im α hα x ht) ?_
    rw [P.radialRootLogarithm_ofReal_add_smul α hα]
    exact htne
  · exact Eventually.of_forall fun _ h => (hα h).elim

end Langlands.RealReductive.ParabolicPair
