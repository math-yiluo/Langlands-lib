import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentApproximation
import Langlands.Representation.Archimedean.CoverSplitCoordinateGrowth

/-!
# Polynomial growth of exponential factors on the opposite chart

The ambient exponential of an opposite logarithmic coordinate is a polynomial.
The bound on the lifted split logarithm then controls its exponential twists
for any bounded set of parameters.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Filter Langlands.Archimedean Langlands.HarmonicAnalysis.UnitConjugation
open Langlands.LinearLieGroup NormedSpace
open scoped BigOperators Nat _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]

private theorem pow_finrank_eq_zero_of_mem_contractionSpace {q : 𝔸ˣ} {x : 𝔸}
    (hx : x ∈ contractionSpace q) : x ^ Module.finrank ℝ 𝔸 = 0 := by
  have hlim := ((continuous_leftRegularCoefficients (F := ℝ) (R := 𝔸)).continuousAt
    (x := (0 : 𝔸))).tendsto.comp (mem_contractionSpace.mp hx)
  have hc : (fun m : ℕ => leftRegularCoefficients ℝ (unitConjugation (q ^ m)⁻¹ x)) =
      fun _ => leftRegularCoefficients ℝ x := by
    funext m
    exact leftRegularCoefficients_conjugation (q ^ m)⁻¹ x
  change Tendsto (fun m : ℕ => leftRegularCoefficients ℝ (unitConjugation (q ^ m)⁻¹ x))
    atTop (𝓝 (leftRegularCoefficients ℝ (0 : 𝔸))) at hlim
  rw [hc] at hlim
  have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hc0 : leftRegularCoefficients ℝ (0 : 𝔸) = 0 :=
    (leftRegularCoefficients_eq_zero_iff 0).mpr ⟨1, pow_one 0⟩
  have hn : IsNilpotent x := (leftRegularCoefficients_eq_zero_iff x).mp (h0.symm.trans hc0)
  have hCH := Algebra.aeval_self_charpoly_lmul (R := ℝ) x
  rw [(hn.map (Algebra.lmul ℝ 𝔸)).charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at hCH
  exact hCH

private theorem norm_exp_le_of_pow_eq_zero {d : ℕ} {x : 𝔸} (hx : x ^ d = 0) :
    ‖exp x‖ ≤ (d + 1 : ℝ) * max 1 ‖(1 : 𝔸)‖ * (1 + ‖x‖) ^ d := by
  let M := max 1 ‖(1 : 𝔸)‖
  have hM : 1 ≤ M := le_max_left _ _
  have hbase : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  simp only [exp_eq_tsum ℝ]
  rw [tsum_eq_sum (s := Finset.range (d + 1))]
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Finset.range (d + 1), M * (1 + ‖x‖) ^ d := by
        apply Finset.sum_le_sum
        intro n hn
        have hnd : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [norm_smul]
        have hcoeff : ‖(n ! : ℝ)⁻¹‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast n.factorial_pos)
        have hnPow : ‖x ^ n‖ ≤ M * (1 + ‖x‖) ^ d := by
          cases n with
          | zero =>
              rw [pow_zero]
              exact (le_max_right _ _).trans (le_mul_of_one_le_right
                (zero_le_one.trans hM) (one_le_pow₀ hbase))
          | succ n =>
              exact (norm_pow_le' _ (Nat.succ_pos _)).trans
                (((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
                  (pow_le_pow_right₀ hbase hnd)).trans
                  (le_mul_of_one_le_left (by positivity) hM))
        exact (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans hnPow
      _ = _ := by simp [M, mul_assoc]
  · intro n hn
    have hdn : d ≤ n := by
      have := not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
      omega
    rw [pow_eq_zero_of_le hdn hx, smul_zero]

namespace ParabolicPair

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)

include hp in
/-- The algebraic scale of the lifted opposite exponential is bounded by a fixed
polynomial of degree the ambient real dimension. -/
theorem exists_coverAlgebraicScale_coverExp_opposite_le :
    ∃ C ≥ (1 : ℝ), ∀ Y : P.oppositePair.nilradicalLieSpace,
      coverAlgebraicScale R p (R.coverExp p (Y : R.lieAlgebra)) ≤
        C * (1 + ‖Y‖) ^ Module.finrank ℝ 𝔸 := by
  let d := Module.finrank ℝ 𝔸
  let M := max 1 ‖(1 : 𝔸)‖
  let C := (d + 1 : ℝ) * M
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg d)) (le_max_left _ _)
  have hnorm (Y : P.oppositePair.nilradicalLieSpace) :
      ‖(R.toUnits (p (R.coverExp p (Y : R.lieAlgebra))) : 𝔸)‖ ≤
        C * (1 + ‖Y‖) ^ d := by
    rw [R.project_coverExp p hp, R.coe_toUnits_exp]
    exact norm_exp_le_of_pow_eq_zero
      (pow_finrank_eq_zero_of_mem_contractionSpace
        (P.oppositePair.nilradical_le_contractionSpace Y.property))
  refine ⟨C, hC, fun Y => ?_⟩
  unfold coverAlgebraicScale
  apply max_le (one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg Y))))
  refine max_le (hnorm Y) ?_
  rw [← map_inv, ← map_inv, ← R.coverExp_neg p hp]
  simpa only [Submodule.coe_neg, norm_neg] using hnorm (-Y)

/-- The exponential of the parameter applied to the split logarithm of the
lifted opposite exponential. -/
def coverOppositeParameterFactor (hP : IsMinimalParabolicPair P)
    (ℓ : P.splitPart →L[ℝ] ℂ) (Y : P.oppositePair.nilradicalLieSpace) : ℂ :=
  Complex.exp (ℓ (P.coverSplitCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra))))

/-- Evaluating a bounded real-linear complex parameter on the lifted split
coordinate gives an exponential with uniform polynomial growth on the opposite chart. -/
theorem exists_norm_exp_coverSplitCoordinate_opposite_le (hP : IsMinimalParabolicPair P)
    (L : ℝ) : ∃ C ≥ (1 : ℝ), ∃ n : ℕ, ∀ (ℓ : P.splitPart →L[ℝ] ℂ), ‖ℓ‖ ≤ L →
      ∀ Y : P.oppositePair.nilradicalLieSpace,
        ‖P.coverOppositeParameterFactor p hp hP ℓ Y‖ ≤
          C * (1 + ‖Y‖) ^ n := by
  obtain ⟨B, hB, C₁, hC₁, hsplit⟩ := P.exists_exp_norm_coverSplitCoordinate_le p hp hP
  obtain ⟨C₂, hC₂, hscale⟩ := P.exists_coverAlgebraicScale_coverExp_opposite_le p hp
  obtain ⟨m, hm⟩ := exists_nat_ge (B * L)
  refine ⟨(C₁ * C₂) ^ m, one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC₁ hC₂),
    Module.finrank ℝ 𝔸 * m, fun ℓ hℓ Y => ?_⟩
  let g := R.coverExp p (Y : R.lieAlgebra)
  let X := P.coverSplitCoordinate p hp hP g
  have hX : Real.exp (‖X‖ / B) ≤ (C₁ * C₂) * (1 + ‖Y‖) ^ Module.finrank ℝ 𝔸 := by
    exact (hsplit g).trans ((mul_le_mul_of_nonneg_left (hscale Y) (zero_le_one.trans hC₁)).trans_eq
      (mul_assoc _ _ _).symm)
  change ‖Complex.exp (ℓ X)‖ ≤ _
  rw [Complex.norm_exp]
  calc
    Real.exp (ℓ X).re ≤ Real.exp ((m : ℝ) * (‖X‖ / B)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ‖ℓ X‖ := Complex.re_le_norm _
        _ ≤ ‖ℓ‖ * ‖X‖ := ℓ.le_opNorm _
        _ ≤ L * ‖X‖ := mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
        _ = (B * L) * (‖X‖ / B) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (div_nonneg (norm_nonneg _) hB.le)
    _ = Real.exp (‖X‖ / B) ^ m := Real.exp_nat_mul _ _
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hX _

end ParabolicPair

end Langlands.RealReductive
