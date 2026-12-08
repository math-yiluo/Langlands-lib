import Langlands.Representation.RealReductive.Instances.ConnectedRealPoints
import Langlands.Shimura.PEL.HarrisKottwitzComponents
import Langlands.Shimura.PEL.HarrisKottwitzRankTwoExchange
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Module

/-! # Connected real points of the Harris similitude group -/

noncomputable section

open Set Topology NumberField
open Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

private theorem exists_polynomial_eval_affine
    {V : Type*} [AddCommGroup V] [Module ℝ V] {p : V → ℝ}
    (hp : p ∈ polynomialFunctions V) (a b : V) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ, P.eval t = p (a + t • b) := by
  induction hp using Algebra.adjoin_induction with
  | mem q hq =>
    obtain ⟨ℓ, rfl⟩ := hq
    refine ⟨Polynomial.C (ℓ a) + Polynomial.X * Polynomial.C (ℓ b), fun t => ?_⟩
    simp [smul_eq_mul]
    exact mul_comm _ _
  | algebraMap c => exact ⟨Polynomial.C c, fun t => by simp⟩
  | add q r _ _ hq hr =>
    obtain ⟨P, hP⟩ := hq
    obtain ⟨Q, hQ⟩ := hr
    exact ⟨P + Q, fun t => by simp [hP, hQ]⟩
  | mul q r _ _ hq hr =>
    obtain ⟨P, hP⟩ := hq
    obtain ⟨Q, hQ⟩ := hr
    exact ⟨P * Q, fun t => by simp [hP, hQ]⟩

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]

private theorem exists_positive_multiplier_curve {n : ℕ}
    (D : CentralSimpleUnitaryData E F A n) {Φ : (E →+* ℝ) → (F →+* ℂ)}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (g : D.rationalInvolution.Points ℝ) (hg : 0 < (multiplier D.rationalInvolution g : ℝ)) :
    ∃ γ : ℝ → D.rationalInvolution.Points ℝ, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = g := by
  let σ := D.rationalInvolution
  let : Module.Finite ℚ A := D.finite_rat
  let a := scale σ g
  have ha : 0 < (a : ℝ) := scale_mem_positiveRealScalars σ g
  have hasq : a ^ 2 = multiplier σ g := by
    apply Units.ext
    change Real.sqrt |(multiplier σ g : ℝ)| ^ 2 = (multiplier σ g : ℝ)
    rw [abs_of_pos hg, Real.sq_sqrt hg.le]
  have hnorm : multiplier σ (normalized σ g).val = 1 := by
    change multiplier σ ((scalarPoint σ a)⁻¹ * g) = 1
    rw [map_mul, map_inv, multiplier_scalarPoint, hasq, inv_mul_cancel]
  obtain ⟨γ, hγ, hγ₀, hγ₁, _⟩ := exists_multiplierOne_curve D C (normalized σ g).val hnorm
  let r (t : ℝ) : ℝˣ := Units.mk0 (Real.exp (t * Real.log (a : ℝ))) (Real.exp_ne_zero _)
  have hr : Continuous r := by
    rw [Units.continuous_iff]
    have h : Continuous (fun t : ℝ => Real.exp (t * Real.log (a : ℝ))) :=
      Real.continuous_exp.comp (continuous_id.mul continuous_const)
    exact ⟨h, by
      simp only [Units.val_inv_eq_inv_val]
      exact h.inv₀ (fun _ => Real.exp_ne_zero _)⟩
  have hr₀ : r 0 = 1 := Units.ext (by simp [r])
  have hr₁ : r 1 = a := Units.ext (by simp [r, Real.exp_log ha])
  refine ⟨fun t => scalarPoint σ (r t) * γ t, ((continuous_scalarPoint σ).comp hr).mul hγ,
    by simp [hr₀, hγ₀], ?_⟩
  change scalarPoint σ (r 1) * γ 1 = g
  rw [hr₁, hγ₁]
  exact scalarPoint_mul_normalized σ g

private theorem exists_affine_multiplier_section
    (D : CentralSimpleUnitaryData E F A 2) {Φ : (E →+* ℝ) → (F →+* ℂ)}
    (C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ)
    (hplace : ∀ i : E →+* ℝ, i = C.distinguished) :
    ∃ a b : ℝ ⊗[ℚ] A, ∀ t : ℝ, t ≠ 0 →
      ∃ q : D.rationalInvolution.Points ℝ,
        (multiplier D.rationalInvolution q : ℝ) = t ∧
        (q.val.1 : ℝ ⊗[ℚ] A) = a + t • b := by
  classical
  let σ := D.rationalInvolution
  let τ := σ.baseChange ℝ
  let B := ℝ ⊗[ℚ] A
  let e := D.realMatrixEquiv C
  obtain ⟨exchange, hexchange, hmat⟩ := harrisRankTwoExchange D C hplace
  let s : B := exchange.val.1
  have hs : s * s = 1 := by
    apply e.injective
    rw [map_mul, map_one]
    funext i
    change pointMatrices D C exchange i * pointMatrices D C exchange i = 1
    rw [hmat i]
    ext j k
    fin_cases j <;> fin_cases k <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hτs : τ s = -s := by
    have h := (τ.mem_similitudes_iff exchange.val).mp exchange.property
    change s * τ s = algebraMap ℝ B (multiplier σ exchange : ℝ) at h
    rw [hexchange] at h
    have hsτ : s * τ s = -1 := by simpa using h
    calc
      τ s = s * (s * τ s) := by rw [← mul_assoc, hs, one_mul]
      _ = -s := by rw [hsτ, mul_neg, mul_one]
  let a : B := (1 / 2 : ℝ) • (1 + s)
  let b : B := (1 / 2 : ℝ) • (1 - s)
  refine ⟨a, b, fun t ht => ?_⟩
  have hprod : (a + t • b) * τ (a + t • b) = algebraMap ℝ B t := by
    have hline : a + t • b = ((1 + t) / 2) • (1 : B) + ((1 - t) / 2) • s := by
      dsimp [a, b]
      module
    rw [hline, τ.apply_add, τ.apply_smul, τ.apply_smul, τ.apply_one, hτs, smul_neg,
      ← sub_eq_add_neg, Algebra.algebraMap_eq_smul_one]
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hs]
    module
  have hmatrix :
      e (a + t • b) * harrisArchimedeanInvolution 2 (E →+* ℝ) C.distinguished (e (a + t • b)) =
        algebraMap ℝ _ t := by
    rw [← D.realMatrixEquiv_involution C, ← map_mul, hprod, AlgEquiv.commutes]
  obtain ⟨q, hq, hqx⟩ :=
    exists_point_of_mul_involution_eq_scalar D C (e (a + t • b)) (Units.mk0 t ht) hmatrix
  exact ⟨q, congrArg Units.val hq, e.injective hqx⟩

/-- Every Harris similitude lies in the polynomial vanishing locus of its identity component. -/
theorem harrisSimilitudeConnectedRealPoints :
    HarrisSimilitudeConnectedRealPointsStatement.{u, v, w} := by
  intro E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D Φ C
  let : Module.Finite ℚ A := D.finite_rat
  let σ := D.rationalInvolution
  refine ⟨range_similitudeToUnits σ, ?_⟩
  intro p hp hzero u hu
  change u ∈ similitudeHull σ at hu
  rw [← range_similitudeToUnits σ] at hu
  obtain ⟨g, rfl⟩ := hu
  have hpositive (y : σ.Points ℝ) (hy : 0 < (multiplier σ y : ℝ)) :
      p (similitudeToUnits σ y) = 0 := by
    obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := exists_positive_multiplier_curve D C y hy
    let f (z : σ.Points ℝ) : similitudeHull σ :=
      ⟨similitudeToUnits σ z, by
        rw [← range_similitudeToUnits σ]
        exact ⟨z, rfl⟩⟩
    have hf : Continuous f := (isEmbedding_similitudeToUnits σ).continuous.subtype_mk _
    have h₀ : f (γ 0) = 1 := by rw [hγ₀]; exact Subtype.ext (map_one _)
    have h₁ : f (γ 1) = f y := congrArg f hγ₁
    exact hzero (f y) ((isPreconnected_range (hf.comp hγ)).subset_connectedComponent
      ⟨0, h₀⟩ ⟨1, h₁⟩)
  rcases lt_or_gt_of_ne (multiplier σ g).ne_zero with hg | hg
  · obtain ⟨rfl, hplace⟩ := rankTwo_singlePlace_of_multiplier_neg D C g hg
    obtain ⟨a, b, hsection⟩ := exists_affine_multiplier_section D C hplace
    obtain ⟨q₀, hq₀, hq₀x⟩ := hsection _ (multiplier σ g).ne_zero
    let k := q₀⁻¹ * g
    have hk : multiplier σ k = 1 := by
      have h : multiplier σ q₀ = multiplier σ g := Units.ext hq₀
      change multiplier σ (q₀⁻¹ * g) = 1
      rw [map_mul, map_inv, h, inv_mul_cancel]
    let a' : SimilitudeAmbient A := (a * (k.val.1 : ℝ ⊗[ℚ] A), 0)
    let b' : SimilitudeAmbient A := (b * (k.val.1 : ℝ ⊗[ℚ] A), 1)
    have hline (q : σ.Points ℝ) (t : ℝ) (hq : (multiplier σ q : ℝ) = t)
        (hqx : (q.val.1 : ℝ ⊗[ℚ] A) = a + t • b) :
        (similitudeToUnits σ (q * k) : SimilitudeAmbient A) = a' + t • b' := by
      apply SimilitudeAmbient.ext
      · change (q.val.1 : ℝ ⊗[ℚ] A) * (k.val.1 : ℝ ⊗[ℚ] A) = _
        rw [hqx, add_mul, smul_mul_assoc]
        rfl
      · change (multiplier σ (q * k) : ℝ) = 0 + t * 1
        rw [map_mul, hk, mul_one, hq, mul_one, zero_add]
    obtain ⟨P, hP⟩ := exists_polynomial_eval_affine hp a' b'
    have hroots : Ioi (0 : ℝ) ⊆ {t | P.IsRoot t} := by
      intro t ht
      obtain ⟨q, hq, hqx⟩ := hsection t (ne_of_gt ht)
      change P.eval t = 0
      rw [hP, ← hline q t hq hqx]
      apply hpositive
      rw [map_mul, hk, mul_one, hq]
      exact ht
    have hP₀ : P = 0 := by
      by_contra hne
      exact (Ioi_infinite 0) ((Polynomial.finite_setOfPred_isRoot hne).subset hroots)
    have heq : q₀ * k = g := mul_inv_cancel_left q₀ g
    change p (similitudeToUnits σ g) = 0
    rw [← heq, hline q₀ _ hq₀ hq₀x, ← hP, hP₀, Polynomial.eval_zero]
  · exact hpositive g hg

end Langlands.RealReductive
