import Langlands.Analysis.CoordinateGermJetBounds
import Langlands.Representation.RealReductive.UnitaryLieAngleChamberBounds
import Langlands.Representation.RealReductive.UnitaryLieHigherRadial
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Uniform derivatives of weighted Lie orbital integrals

Finite generation over the Cartan characteristic-coefficient algebra lets
all derivative orders use the same gap exponent. The radial operators absorb
the coefficients of a module decomposition into the ambient test. Bounds for
the remaining bounded-degree operators combine with the inward Taylor
estimate to give bounds up to the walls.
-/

open Filter Function Langlands.Analysis MeasureTheory MeasureTheory.Measure Set Topology
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Idx" => ι × Fin n
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤

open private contDiff_lieVandermonde from
  Langlands.Representation.RealReductive.UnitaryLieWeightedQuadraticRadial

/-- The regular angle vectors of the linear diagonal Cartan. -/
def unitaryLieRegularAngles : Set Angles := {θ | ∀ i, Injective fun a => θ (i, a)}

/-- The regular locus is the nonvanishing locus of the linear Vandermonde. -/
theorem mem_unitaryLieRegularAngles_iff_vandermonde_ne_zero (θ : Angles) :
    θ ∈ unitaryLieRegularAngles ↔ unitaryLieVandermonde θ ≠ 0 := by
  have hprod : unitaryLieVandermonde θ ≠ 0 ↔
      ∀ i (a b : Fin n), a < b → θ (i, a) ≠ θ (i, b) := by
    simp only [unitaryLieVandermonde, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
    constructor
    · intro h i a b hab he
      exact h i a b (by simp [hab, he])
    · intro h i a b
      by_cases hab : a < b
      · rw [ite_eq_left hab]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (h i a b hab))) Complex.I_ne_zero
      · simp [hab]
  rw [hprod]
  constructor
  · intro h i a b hab he
    exact (ne_of_lt hab) (h i he)
  · intro h i a b he
    rcases lt_trichotomy a b with hab | hab | hba
    · exact (h i a b hab he).elim
    · exact hab
    · exact (h i b a hba he.symm).elim

omit [Fintype ι] in
private theorem regular_of_separation {δ : ℝ} {θ : Angles} (hδ : 0 < δ)
    (hgap : HasUnitaryLieAngleSeparation δ θ) : θ ∈ unitaryLieRegularAngles := by
  intro i a b he
  change θ (i, a) = θ (i, b) at he
  by_contra hn
  have h := hgap i a b hn
  rw [he, sub_self, abs_zero] at h
  exact (not_le_of_gt hδ) h

set_option maxHeartbeats 600000 in
private theorem weightedLieOrbital_low_derivative_bounds
    (μ : Measure G) [IsHaarMeasure μ] (F : Tests) {r : ℝ} (hr : 0 ≤ r) (D : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (θ : Angles),
      0 < δ → δ ≤ 1 → ‖θ‖ ≤ r → HasUnitaryLieAngleSeparation δ θ →
      ∀ k ≤ D, ‖iteratedFDeriv ℝ k (unitaryWeightedLieOrbital μ F.toFun) θ‖ ≤
        B * δ⁻¹ ^ (n * (2 * D + 2 * Module.finrank ℝ A)) := by
  let Φ := unitaryLieTorusOrbitGroupIntegral μ F.toFun
  let V := unitaryLieVandermonde (ι := ι) (n := n)
  let N (k : ℕ) := n * (2 * k + 2 * Module.finrank ℝ A)
  have hV : ContDiff ℝ ∞ V := contDiff_lieVandermonde
  choose C hC using fun k => hasUnitaryLieAngleDerivativeBound_integral μ F.contDiff F.hasCompactSupport hr k
  have hVbound (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ θ : Angles,
      ‖θ‖ ≤ r → ‖iteratedFDeriv ℝ k V θ‖ ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Angles) r).exists_bound_of_continuousOn
      (hV.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
    exact ⟨max 0 K, le_max_left _ _, fun θ hθ =>
      (hK θ (by simpa using hθ)).trans (le_max_right _ _)⟩
  choose K hK using hVbound
  let M (k : ℕ) := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * K i * C (k - i)
  have hM (k : ℕ) : 0 ≤ M k := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK i).1) (hC (k - i)).1
  refine ⟨∑ k ∈ Finset.range (D + 1), M k, Finset.sum_nonneg (fun k _ => hM k), ?_⟩
  intro δ θ hδ hδ₁ hθr hgap k hk
  have hΦ : ContDiffAt ℝ ∞ Φ θ := ((hC 0).2 δ θ hδ hδ₁ hθr hgap).1
  obtain ⟨s, hs, hΦs⟩ := hΦ.contDiffOn (m := (k : ℕ)) (by simp) (by simp)
  obtain ⟨u, hus, hu, hθu⟩ := mem_nhds_iff.mp hs
  have hb := norm_iteratedFDerivWithin_mul_le (hV.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffOn
    (hΦs.mono hus) hu.uniqueDiffOn hθu (n := k) le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ hu hθu] at hb
  change ‖iteratedFDeriv ℝ k (fun y => V y * Φ y) θ‖ ≤ _
  refine hb.trans ?_
  have hpow (i : ℕ) : δ⁻¹ ^ N (k - i) ≤ δ⁻¹ ^ N D := by
    apply pow_le_pow_right₀ ((one_le_inv₀ hδ).2 hδ₁)
    dsimp [N]
    gcongr
    exact (Nat.sub_le _ _).trans hk
  have hpow₀ : 0 ≤ δ⁻¹ ^ N D := pow_nonneg (inv_nonneg.mpr hδ.le) _
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * K i * (C (k - i) * δ⁻¹ ^ N D) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hK i).1)
      · exact mul_le_mul_of_nonneg_left ((hK i).2 θ hθr) (Nat.cast_nonneg _)
      · exact (((hC (k - i)).2 δ θ hδ hδ₁ hθr hgap).2).trans
          (mul_le_mul_of_nonneg_left (hpow i) (hC (k - i)).1)
    _ = M k * δ⁻¹ ^ N D := by simp only [M, Finset.sum_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_range_succ_iff.mpr hk)) hpow₀

set_option maxHeartbeats 750000 in
/-- One inverse-gap exponent controls every derivative order of the
weighted orbital integral, for all tests and signatures. -/
theorem exists_unitaryWeightedLieOrbital_gapExponent :
    ∃ N : ℕ, ∀ (p : ι → ℕ) (μ : Measure (productUnitaryGroup ι n p)) [IsHaarMeasure μ]
      (F : Tests) {r : ℝ}, 0 ≤ r → ∀ k,
      HasUnitaryLieAngleDerivativeBound (unitaryWeightedLieOrbital μ F.toFun) r k N := by
  obtain ⟨s, D, hD, hgen⟩ := exists_unitaryBlockCartanCoefficientAlgebra_generators ℂ (fun _ : ι => n)
  let N := n * (2 * D + 2 * Module.finrank ℝ A)
  refine ⟨N, ?_⟩
  intro p μ _ F r hr k
  let _ : DecidableEq Idx := Classical.decEq _
  let Φ := unitaryWeightedLieOrbital μ F.toFun
  let e (v : Σ _ : ι, Fin n) : Idx := (v.1, v.2)
  let ρ := MvPolynomial.rename (R := ℂ) e
  have hword (a : Fin k → Idx) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (θ : Angles),
      0 < δ → δ ≤ 1 → ‖θ‖ ≤ r → HasUnitaryLieAngleSeparation δ θ →
      ‖iteratedFDeriv ℝ k Φ θ (fun i => Pi.single (a i) 1)‖ ≤ B * δ⁻¹ ^ N := by
    let b (i : Fin k) : Σ _ : ι, Fin n := ⟨(a i).1, (a i).2⟩
    obtain ⟨c, hc⟩ := hgen (coordinateWordMonomial b)
    choose T hT using fun q : s => exists_unitaryLieCartan_radialTest p (c q).property
    choose C hC using fun q : s => weightedLieOrbital_low_derivative_bounds μ (T q F) hr D
    let K (q : s) := ∑ d ∈ (ρ q.val).support, ‖(ρ q.val).coeff d‖
    have hK (q : s) : 0 ≤ K q := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨∑ q : s, K q * C q, Finset.sum_nonneg (fun q _ => mul_nonneg (hK q) (hC q).1), ?_⟩
    intro δ θ hδ hδ₁ hθr hgap
    have hθ : θ ∈ unitaryLieRegularAngles := regular_of_separation hδ hgap
    let W := unitaryWeightedLieOrbitalGerm μ θ hθ
    let Aθ := coordinateGermDifferential θ
    let E := SmoothComplexGerm.eval θ
    have hΦ : ContDiffAt ℝ ∞ Φ θ :=
      contDiffAt_unitaryWeightedLieOrbital μ F.contDiff F.hasCompactSupport hθ
    have hdecomp : iteratedFDeriv ℝ k Φ θ (fun i => Pi.single (a i) 1) =
        ∑ q : s, E (Aθ (ρ q.val) (W (T q F))) := by
      rw [← eval_coordinateGermDifferential_ofFn hΦ a]
      change E (Aθ (coordinateWordMonomial a) (W F)) = _
      have hrename : ρ (coordinateWordMonomial b) = coordinateWordMonomial a :=
        rename_coordinateWordMonomial e b
      rw [← hrename, hc]
      simp only [_root_.map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm (c q : MvPolynomial _ ℂ) q.val, map_mul, map_mul,
        Module.End.mul_apply, ← hT q μ θ hθ F]
    have hterm (q : s) : ‖E (Aθ (ρ q.val) (W (T q F)))‖ ≤ K q * (C q * δ⁻¹ ^ N) := by
      have hsmooth := contDiffAt_unitaryWeightedLieOrbital μ (T q F).contDiff (T q F).hasCompactSupport hθ
      have hdeg : (ρ q.val).totalDegree ≤ D :=
        (MvPolynomial.totalDegree_rename_le e q.val).trans (hD q.val q.property)
      exact norm_eval_coordinateGermDifferential_le (ρ q.val) hsmooth fun j hj =>
        (hC q).2 δ θ hδ hδ₁ hθr hgap j (hj.trans hdeg)
    rw [hdecomp, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => (hterm q).trans_eq (mul_assoc ..).symm)
  choose B hB using hword
  let C := ∑ a : Fin k → Idx, B a
  have hC : 0 ≤ C := Finset.sum_nonneg fun a _ => (hB a).1
  refine ⟨(Fintype.card (Fin k → Idx) : ℝ) * C, by positivity, ?_⟩
  intro δ θ hδ hδ₁ hθr hgap
  have hθ : θ ∈ unitaryLieRegularAngles := regular_of_separation hδ hgap
  refine ⟨contDiffAt_unitaryWeightedLieOrbital μ F.contDiff F.hasCompactSupport hθ, ?_⟩
  have hpow : 0 ≤ δ⁻¹ ^ N := pow_nonneg (inv_nonneg.mpr hδ.le) _
  rw [mul_assoc]
  refine opNorm_le_card_mul_of_coordinate_bound _ (mul_nonneg hC hpow) fun a => ?_
  exact ((hB a).2 δ θ hδ hδ₁ hθr hgap).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => (hB i).1) (Finset.mem_univ a)) hpow)

/-- All derivatives of the weighted Lie orbital integral are bounded
on the regular locus in a fixed ball, uniformly over the chambers. -/
theorem exists_iteratedFDeriv_bound_unitaryWeightedLieOrbital
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ unitaryLieRegularAngles, ‖θ‖ ≤ r →
      ‖iteratedFDeriv ℝ k (unitaryWeightedLieOrbital μ F) θ‖ ≤ B := by
  let f : Tests := ⟨F, hF, hS, subset_univ _⟩
  obtain ⟨N, hN⟩ := exists_unitaryWeightedLieOrbital_gapExponent (ι := ι) (n := n)
  obtain ⟨B, hB, hbound⟩ := exists_iteratedFDeriv_bound_of_unitaryLieAngleDerivativeBounds
    (r := r) (N := N) (hN p μ f (add_nonneg hr (Nat.cast_nonneg n))) k
  refine ⟨B, hB, fun θ hθ hθr => ?_⟩
  let w (i : ι) := Tuple.sort fun a : Fin n => θ (i, a)
  exact hbound w θ (fun i => (Tuple.monotone_sort _).strictMono_of_injective
    ((hθ i).comp (w i).injective)) hθr

end

end Langlands.RealReductive
