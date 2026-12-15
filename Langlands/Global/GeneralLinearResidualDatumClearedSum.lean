import Langlands.Global.GeneralLinearResidualDatumPerturbedWeight
import Langlands.Global.GeneralLinearResidualIntervalClearedDecay

/-! # Bounds on grouped Laplace sums after clearing linear factors -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Metric Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour

variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    {ι κ : Type*} {f : (Fin b → ℝ) → ℂ}
    {D : HeightIntervalChart b} {x : D.Centre}
    {u : IntervalCentreEuclideanSpace D.m D.d} {hu : ‖u‖ = 1} {l r : ℝ}
    {g : (ℝ ∙ u)ᗮ → ℂ → ℂ}
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- A holomorphic auxiliary slice of the grouped value can be estimated
away from its clearing roots by a finite expansion. Only the coefficients
after clearing are required to be polynomially bounded. -/
def HasClearedLaplaceExpansion (f : (Fin b → ℝ) → ℂ) (W : Finset ι) (i : ι → Fin C.l)
    (S : Finset κ) (x : D.Centre) (hu : ‖u‖ = 1) (l r : ℝ) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) : Prop :=
  ∃ (K : Set (Fin b → ℂ)) (R B : ℝ) (N : ℕ), IsCompact K ∧ 0 < R ∧ 0 ≤ B ∧
    ∀ w ζ, ζ.re ∈ Icc l r → ∃ (G : ℂ → ℂ) (q : κ → ℂ), G 0 = g w ζ ∧
      DifferentiableOn ℂ G (closedBall 0 (S.card * R)) ∧
      ∀ z ∈ closedBall 0 (S.card * R), (∏ j ∈ S, (z - q j)) ≠ 0 →
        ∃ (s : ι → Fin b → ℂ) (c : ι → ℂ),
          (∀ j ∈ W, s j ∈ K ∧ ‖c j‖ ≤ B * (1 + ‖unitLineCoordinates u hu (w, ζ.im)‖) ^ N) ∧
          (∏ j ∈ S, (z - q j)) * G z =
            ∑ j ∈ W, C.laplaceWeight f (i j) (D.lineParameter x u w ζ + s j) * c j

private theorem decay_mul {t B M x y : ℝ} {N p : ℕ}
    (ht : 0 < t) (hx : 0 ≤ x) (hB : 0 ≤ B) (h : t ^ (p + N) * x ≤ M)
    (hy : y ≤ B * t ^ N) : x * y ≤ M * B * t ^ (-(p : ℝ)) := by
  rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ x * (B * t ^ N) * t ^ p := by gcongr
    _ = t ^ (p + N) * x * B := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hB

variable {C} {W : Finset ι} {i : ι → Fin C.l} {S : Finset κ}

theorem HasClearedLaplaceExpansion.clearedDecay
    (h : C.HasClearedLaplaceExpansion f W i S x hu l r g)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hD : D.MatchesRanks d) :
    HasClearedIntervalStripDecay S hu l r g := by
  obtain ⟨K, R, B, N, hK, hR, hB, H⟩ := h
  let p := Module.finrank ℝ E + 1
  choose M hM hbound using fun j =>
    C.laplaceWeight_perturbed_strip hf hs (i j) D hD x hu l r (p + N) hK
  have hsum : 0 ≤ ∑ j ∈ W, M j * B := Finset.sum_nonneg fun j _ => mul_nonneg (hM j) hB
  refine ⟨R, ∑ j ∈ W, M j * B, p, hR, hsum, by exact_mod_cast Nat.lt_succ_self _, ?_⟩
  intro w ζ hζ
  obtain ⟨G, q, he, hG, hex⟩ := H w ζ hζ
  refine ⟨G, q, he, hG, fun z hz => ?_⟩
  by_cases heq : (∏ j ∈ S, (z - q j)) = 0
  · rw [heq, zero_mul, norm_zero]
    exact mul_nonneg hsum (by positivity)
  obtain ⟨s, c, hc, he'⟩ := hex z hz heq
  rw [he', Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul]
  exact decay_mul (by positivity) (norm_nonneg _) hB
    (hbound j w ζ hζ (s j) (hc j hj).1) (hc j hj).2

theorem HasClearedLaplaceExpansion.regular
    (h : C.HasClearedLaplaceExpansion f W i S x hu l r g)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hD : D.MatchesRanks d)
    (hg : ∀ᵐ w, DifferentiableOn ℂ (g w) (Icc l r ×ℂ univ))
    (hm : Measurable (Function.uncurry g)) : IsRegularIntervalStrip hu l r g :=
  (h.clearedDecay hf hs hD).regular hg hm

end Langlands.Global.GeneralLinearResidual.DatumGramContour
