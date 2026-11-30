import Langlands.Global.RankinSelberg.ComplexTwoBlockBounds
import Langlands.Analysis.DominatedHolomorphicIntegral

/-! # Continuation of the chamber identity to arbitrary block exponents

For arbitrary block exponents `q = (q₁, q₂)` and `Re s` large, the two-block Jacquet integral of
the induced section converges absolutely and equals the canonical Jacquet family of `GL_N(ℂ)` at
the twisted exponent, evaluated at the identity. Along the complex line `z ↦ q + z v`,
`v_p = -p`, both sides are holomorphic on a disc containing `0` and a real segment on which the
block exponents lie in their chambers; the chamber identity on the segment and the identity
theorem give the equality at `z = 0`. -/

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockContinuation

open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.LocalFactor.Archimedean (complexScaledCharacter)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (leviModulus heightPower leviModulus_pos)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
open ComplexCompactProfileFamily (IsCompactProfile)
open ComplexJacquetChamberHolomorphic (chamber)
open ComplexJacquetContinuation (canonicalJacquetFamily canonicalJacquetFamily_properties)
open ComplexTwoBlockLeviIwasawa
open ComplexTwoBlockStandard (twistExponent)
open ComplexTwoBlockSection (inducedSection sectionMap_apply)
open ComplexTwoBlockLevi (differentiable_leviFunctional)
open ComplexTwoBlockUnipotentMeasure (columnMeasure columnsMatrix)
open ComplexTwoBlockChamberIdentity (openCell chamber_identity)
open ComplexTwoBlockBounds

variable {r t : ℕ}

/-! ### The twisted exponent in the chamber -/

theorem twistExponent_mem_chamber {q₁ : Fin (r + 1) → ℂ} {q₂ : Fin (t + 1) → ℂ} {s : ℂ}
    (hq₁ : q₁ ∈ chamber r) (hq₂ : q₂ ∈ chamber t)
    (hcross : (q₂ 0).re - (q₁ (Fin.last r)).re < s.re) :
    twistExponent q₁ q₂ s ∈ chamber (r + t + 1) := by
  intro i
  have hN : ((r + t + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : r + t + 2 ≠ 0)
  rcases lt_trichotomy (i : ℕ) r with hi | hi | hi
  · have h1 : (i.succ : Fin (r + t + 2)) = blockEquiv r t (Sum.inl ⟨i + 1, by omega⟩) :=
      Fin.ext (by simp)
    have h2 : (i.castSucc : Fin (r + t + 2)) = blockEquiv r t (Sum.inl ⟨i, by omega⟩) :=
      Fin.ext (by simp)
    change (twistExponent q₁ q₂ s i.succ).re < (twistExponent q₁ q₂ s i.castSucc).re
    rw [h1, h2]
    simp only [twistExponent, join_inl, Complex.add_re]
    have := hq₁ ⟨i, hi⟩
    simp only [Fin.succ_mk, Fin.castSucc_mk] at this
    linarith
  · have h1 : (i.succ : Fin (r + t + 2)) = blockEquiv r t (Sum.inr 0) := Fin.ext (by simp; omega)
    have h2 : (i.castSucc : Fin (r + t + 2)) = blockEquiv r t (Sum.inl (Fin.last r)) :=
      Fin.ext (by simp; omega)
    change (twistExponent q₁ q₂ s i.succ).re < (twistExponent q₁ q₂ s i.castSucc).re
    rw [h1, h2]
    simp only [twistExponent, join_inl, join_inr, Complex.add_re, Complex.sub_re]
    have hsplit : (s * ((t + 1 : ℕ) : ℂ) / ((r + t + 2 : ℕ) : ℂ)).re +
        (s * ((r + 1 : ℕ) : ℂ) / ((r + t + 2 : ℕ) : ℂ)).re = s.re := by
      rw [← Complex.add_re]
      congr 1
      field_simp
      push_cast
      ring
    linarith
  · have h1 : (i.succ : Fin (r + t + 2)) = blockEquiv r t (Sum.inr ⟨i - r, by omega⟩) :=
      Fin.ext (by simp; omega)
    have h2 : (i.castSucc : Fin (r + t + 2)) = blockEquiv r t (Sum.inr ⟨i - (r + 1), by omega⟩) :=
      Fin.ext (by simp; omega)
    change (twistExponent q₁ q₂ s i.succ).re < (twistExponent q₁ q₂ s i.castSucc).re
    rw [h1, h2]
    simp only [twistExponent, join_inr, Complex.sub_re]
    have := hq₂ ⟨i - (r + 1), by omega⟩
    have e1 : (⟨i - (r + 1), by omega⟩ : Fin t).succ = ⟨i - r, by omega⟩ := Fin.ext (by simp; omega)
    have e2 : (⟨i - (r + 1), by omega⟩ : Fin t).castSucc = ⟨i - (r + 1), by omega⟩ := rfl
    rw [e1, e2] at this
    linarith

/-! ### The integrand -/

variable (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) {l₁ : Fin (r + 1) → ℤ} {l₂ : Fin (t + 1) → ℤ}
  {φ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ} (hφ : IsCompactProfile (join l₁ l₂) φ)

/-- The two-block Jacquet integrand `f(w u'(X)) H(w u'(X))^s ψ_(-a)(X_(t,0))`. -/
def integrand (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) (s : ℂ)
    (X : Fin (r + 1) → Fin (t + 1) → ℂ) : ℂ :=
  inducedSection μ a hφ q₁ q₂ (openCell X) * heightPower ℂ r t s (openCell X) *
    (complexScaledCharacter (-a)).complex (X 0 (Fin.last t))

theorem norm_heightPower (s : ℂ) (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    ‖heightPower ℂ r t s g‖ = leviModulus ℂ r t (leviPart g) ^ (s.re / ((r + t + 2 : ℕ) : ℝ)) := by
  rw [heightPower_eq_leviPart, Complex.norm_exp, Real.rpow_def_of_pos (leviModulus_pos _)]
  congr 1
  have h : s / ((r + t + 2 : ℕ) : ℂ) = ((1 / ((r + t + 2 : ℕ) : ℝ) : ℝ) : ℂ) * s := by
    push_cast
    ring
  rw [h, mul_assoc, Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  ring

theorem norm_integrand_le {q₁ : Fin (r + 1) → ℂ} {q₂ : Fin (t + 1) → ℂ} {C : ℝ} {M : ℕ}
    (hC : 0 ≤ C) (hbound : ∀ g, ‖inducedSection μ a hφ q₁ q₂ g‖ ≤
      C * Real.sqrt (leviModulus ℂ r t (leviPart g)) * max 1 (complexMatrixHeight g) ^ M)
    {s : ℂ} (hs : 0 ≤ s.re) (X : Fin (r + 1) → Fin (t + 1) → ℂ) :
    ‖integrand μ a hφ q₁ q₂ s X‖ ≤
      C * (4 * ((r + t + 2 : ℕ) : ℝ) ^ 3) ^ M *
        rho (columnsMatrix X) ^ ((M : ℝ) - (((r + t + 2 : ℕ) : ℝ) / 2 + s.re)) := by
  set g := openCell X
  set δ := leviModulus ℂ r t (leviPart g)
  set ρ := rho (columnsMatrix X)
  set n : ℝ := ((r + t + 2 : ℕ) : ℝ)
  have hn : 0 < n := by positivity
  have hδ : 0 < δ := leviModulus_pos _
  have hρ : 1 ≤ ρ := one_le_rho _
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hδρ : δ ≤ (ρ ^ (r + t + 2))⁻¹ := leviModulus_openCell_le (columnsMatrix X)
  have hH : max 1 (complexMatrixHeight g) ≤ 4 * n ^ 3 * ρ := max_height_openCell_le _
  unfold integrand
  rw [norm_mul, norm_mul, Langlands.HarmonicAnalysis.UnitaryAdditiveCharacter.norm_complex, mul_one,
    norm_heightPower]
  set e : ℝ := 1 / 2 + s.re / n
  have he : 0 ≤ e := by positivity
  have hδe : δ ^ e ≤ ρ ^ (-(n / 2 + s.re)) := by
    calc δ ^ e ≤ ((ρ ^ (r + t + 2))⁻¹) ^ e := Real.rpow_le_rpow hδ.le hδρ he
      _ = ρ ^ (-(n / 2 + s.re)) := by
          rw [← Real.rpow_natCast, Real.inv_rpow (Real.rpow_nonneg hρ0.le _), ← Real.rpow_mul hρ0.le,
            ← Real.rpow_neg hρ0.le]
          congr 1
          simp only [e, n]
          field_simp
  have hsec := hbound g
  have hsqrt : Real.sqrt δ = δ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow δ
  calc ‖inducedSection μ a hφ q₁ q₂ g‖ * δ ^ (s.re / n)
      ≤ (C * Real.sqrt δ * max 1 (complexMatrixHeight g) ^ M) * δ ^ (s.re / n) :=
        mul_le_mul_of_nonneg_right hsec (Real.rpow_nonneg hδ.le _)
    _ ≤ (C * Real.sqrt δ * (4 * n ^ 3 * ρ) ^ M) * δ ^ (s.re / n) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hH _) (by positivity))
          (Real.rpow_nonneg hδ.le _)
    _ = C * (4 * n ^ 3) ^ M * (ρ ^ M * δ ^ e) := by
        rw [hsqrt, mul_pow]
        simp only [e]
        rw [Real.rpow_add hδ]
        ring
    _ ≤ C * (4 * n ^ 3) ^ M * (ρ ^ M * ρ ^ (-(n / 2 + s.re))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδe (by positivity))
          (by positivity)
    _ = C * (4 * n ^ 3) ^ M * ρ ^ ((M : ℝ) - (n / 2 + s.re)) := by
        rw [← Real.rpow_natCast ρ M, ← Real.rpow_add hρ0]
        ring_nf

theorem continuous_integrand (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) (s : ℂ) :
    Continuous (integrand μ a hφ q₁ q₂ s) := by
  unfold integrand
  refine ((((ComplexTwoBlockSection.contMDiff_sectionMap μ a hφ q₁ q₂ _).continuous.comp
    continuous_openCell).mul ((continuous_heightPower s).comp continuous_openCell)).mul ?_)
  exact (complexScaledCharacter (-a)).continuous_complex.comp
    ((continuous_apply (Fin.last t)).comp (continuous_apply 0))

/-! ### The complex line of exponents -/

/-- The first-block exponents `q₁ + z v₁`, `(v₁)_i = -i`. -/
def lineFirst (q₁ : Fin (r + 1) → ℂ) (z : ℂ) : Fin (r + 1) → ℂ := fun i => q₁ i - z * (i : ℕ)

/-- The second-block exponents `q₂ + z v₂`, `(v₂)_j = -(r + 1 + j)`. -/
def lineSecond (q₂ : Fin (t + 1) → ℂ) (z : ℂ) : Fin (t + 1) → ℂ :=
  fun j => q₂ j - z * ((r + 1 + j : ℕ) : ℂ)

theorem differentiable_lineFirst (q₁ : Fin (r + 1) → ℂ) : Differentiable ℂ (lineFirst q₁) :=
  differentiable_pi.2 fun _ => (differentiable_const _).sub (differentiable_id.mul_const _)

theorem differentiable_lineSecond (q₂ : Fin (t + 1) → ℂ) :
    Differentiable ℂ (lineSecond (r := r) q₂) :=
  differentiable_pi.2 fun _ => (differentiable_const _).sub (differentiable_id.mul_const _)

@[simp] theorem lineFirst_zero (q₁ : Fin (r + 1) → ℂ) : lineFirst q₁ 0 = q₁ := by
  funext i
  simp [lineFirst]

@[simp] theorem lineSecond_zero (q₂ : Fin (t + 1) → ℂ) : lineSecond (r := r) q₂ 0 = q₂ := by
  funext j
  simp [lineSecond]

/-- A bound for the real parts of the exponents. -/
def reBound (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) : ℝ :=
  ∑ i, |(q₁ i).re| + ∑ j, |(q₂ j).re|

theorem reBound_nonneg (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) : 0 ≤ reBound q₁ q₂ := by
  unfold reBound
  positivity

theorem abs_re_le₁ (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) (i : Fin (r + 1)) :
    |(q₁ i).re| ≤ reBound q₁ q₂ := by
  unfold reBound
  have h := Finset.single_le_sum (f := fun i => |(q₁ i).re|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  have : 0 ≤ ∑ j, |(q₂ j).re| := by positivity
  linarith

theorem abs_re_le₂ (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) (j : Fin (t + 1)) :
    |(q₂ j).re| ≤ reBound q₁ q₂ := by
  unfold reBound
  have h := Finset.single_le_sum (f := fun j => |(q₂ j).re|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)
  have : 0 ≤ ∑ i, |(q₁ i).re| := by positivity
  linarith

theorem lineFirst_mem_chamber (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) {x : ℝ}
    (hx : 2 * reBound q₁ q₂ < x) : lineFirst q₁ x ∈ chamber r := by
  intro i
  simp only [lineFirst, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Fin.val_succ, Fin.val_castSucc]
  have h1 := abs_re_le₁ q₁ q₂ i.succ
  have h2 := abs_re_le₁ q₁ q₂ i.castSucc
  push_cast
  have := neg_abs_le (q₁ i.castSucc).re
  have := le_abs_self (q₁ i.succ).re
  nlinarith

theorem lineSecond_mem_chamber (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) {x : ℝ}
    (hx : 2 * reBound q₁ q₂ < x) : lineSecond (r := r) q₂ x ∈ chamber t := by
  intro j
  simp only [lineSecond, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Fin.val_succ, Fin.val_castSucc]
  have h1 := abs_re_le₂ q₁ q₂ j.succ
  have h2 := abs_re_le₂ q₁ q₂ j.castSucc
  push_cast
  have := neg_abs_le (q₂ j.castSucc).re
  have := le_abs_self (q₂ j.succ).re
  nlinarith

theorem cross_lt (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) {x : ℝ} (hx : 0 ≤ x) {s : ℂ}
    (hs : 2 * reBound q₁ q₂ < s.re) :
    (lineSecond (r := r) q₂ x 0).re - (lineFirst q₁ x (Fin.last r)).re < s.re := by
  simp only [lineSecond, lineFirst, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Fin.val_zero,
    Fin.val_last]
  have h1 := abs_re_le₂ q₁ q₂ 0
  have h2 := abs_re_le₁ q₁ q₂ (Fin.last r)
  push_cast
  have := le_abs_self (q₂ 0).re
  have := neg_abs_le (q₁ (Fin.last r)).re
  nlinarith

theorem differentiable_twistExponent {Q₁ : ℂ → Fin (r + 1) → ℂ} {Q₂ : ℂ → Fin (t + 1) → ℂ}
    (h₁ : Differentiable ℂ Q₁) (h₂ : Differentiable ℂ Q₂) (s : ℂ) :
    Differentiable ℂ (fun z => twistExponent (Q₁ z) (Q₂ z) s) := by
  refine differentiable_pi.2 fun p => ?_
  obtain ⟨p, rfl⟩ := (blockEquiv r t).surjective p
  rcases p with i | j
  · simp only [twistExponent, join_inl]
    exact (differentiable_pi.1 h₁ i).add_const _
  · simp only [twistExponent, join_inr]
    exact (differentiable_pi.1 h₂ j).sub_const _

/-! ### The continuation -/

/-- **Continuation of the chamber identity.** For `Re s` large the two-block Jacquet integral
converges absolutely and equals the canonical Jacquet family of `GL_N` at the twisted exponent. -/
theorem continuation (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      Integrable (integrand μ a hφ q₁ q₂ s) (columnMeasure μ r t) ∧
      canonicalJacquetFamily (r := r + t + 1) μ (-a) (join l₁ l₂) φ hφ (twistExponent q₁ q₂ s) 1 =
        ∫ X, integrand μ a hφ q₁ q₂ s X ∂(columnMeasure μ r t) := by
  set A := reBound q₁ q₂
  have hA := reBound_nonneg q₁ q₂
  set x₀ : ℝ := 2 * A + 1
  set R : ℝ := x₀ + 2
  have hR : 0 < R := by positivity
  have hK₁ : IsCompact (lineFirst q₁ '' Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall 0 R).image (differentiable_lineFirst q₁).continuous
  have hK₂ : IsCompact (lineSecond (r := r) q₂ '' Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall 0 R).image (differentiable_lineSecond q₂).continuous
  obtain ⟨C, M, hC, hbound⟩ := exists_inducedSection_bound μ a hφ hK₁ hK₂
  refine ⟨max (2 * A) ((M : ℝ) + (((r + 1) * (t + 1) : ℕ) : ℝ) + 1), fun s hs => ?_⟩
  have hsA : 2 * A < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hsM : (M : ℝ) + (((r + 1) * (t + 1) : ℕ) : ℝ) + 1 < s.re :=
    lt_of_le_of_lt (le_max_right _ _) hs
  have hs0 : 0 ≤ s.re := by linarith
  set F : ℂ → (Fin (r + 1) → Fin (t + 1) → ℂ) → ℂ := fun z X =>
    integrand μ a hφ (lineFirst q₁ z) (lineSecond q₂ z) s X with hFdef
  set n : ℝ := ((r + t + 2 : ℕ) : ℝ)
  set B : (Fin (r + 1) → Fin (t + 1) → ℂ) → ℝ := fun X =>
    C * (4 * n ^ 3) ^ M * rho (columnsMatrix X) ^ ((M : ℝ) - (n / 2 + s.re))
  have hB : Integrable B (columnMeasure μ r t) := by
    have hn : 0 < n := by positivity
    have hk : (((r + 1) * (t + 1) : ℕ) : ℝ) < n / 2 + s.re - M := by linarith
    have h := (integrable_rho_rpow μ hk).const_mul (C * (4 * n ^ 3) ^ M)
    refine h.congr (ae_of_all _ fun X => ?_)
    simp only [B]
    congr 2
    ring
  have hbd : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ∀ X, ‖F z X‖ ≤ B X := fun z hz X =>
    norm_integrand_le μ a hφ hC (fun g => hbound _ ⟨z, hz, rfl⟩ _ ⟨z, hz, rfl⟩ g) hs0 X
  have hdiff : ∀ X, DifferentiableOn ℂ (fun z => F z X) (Metric.ball (0 : ℂ) R) := fun X => by
    refine Differentiable.differentiableOn ?_
    change Differentiable ℂ (fun z => ((Real.sqrt (leviModulus ℂ r t (leviPart (openCell X))) : ℝ) : ℂ) *
      ComplexTwoBlockLevi.leviFunctional μ a hφ (lineFirst q₁ z) (lineSecond q₂ z)
        (ComplexTwoBlockSection.translateIn φ (Langlands.Archimedean.ComplexPrincipalSeriesExtension.phaseOrthPart
          (openCell X)) ⟨φ, ComplexTwoBlockLevi.self_mem_translates φ⟩) (leviPart (openCell X)) *
      heightPower ℂ r t s (openCell X) * (complexScaledCharacter (-a)).complex (X 0 (Fin.last t)))
    exact (((differentiable_leviFunctional μ a hφ (differentiable_lineFirst q₁)
      (differentiable_lineSecond q₂) _ _).const_mul _).mul_const _).mul_const _
  have hdom := Langlands.Analysis.dominatedHolomorphicIntegral (E := ℂ)
    (α := Fin (r + 1) → Fin (t + 1) → ℂ) (columnMeasure μ r t) (Metric.ball (0 : ℂ) R) F
    (fun z => (continuous_integrand μ a hφ _ _ s).aestronglyMeasurable) (ae_of_all _ hdiff)
    (fun p hp => by
      have hp' : ‖p‖ < R := by simpa using hp
      refine ⟨(R - ‖p‖) / 2, by linarith, fun q hq => ?_, B, hB, ae_of_all _ fun X q hq => ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hq
        calc ‖q‖ ≤ ‖q - p‖ + ‖p‖ := norm_le_norm_sub_add q p
          _ < R := by linarith
      · refine hbd q ?_ X
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hq
        calc ‖q‖ ≤ ‖q - p‖ + ‖p‖ := norm_le_norm_sub_add q p
          _ ≤ R := by linarith)
  have hW : Differentiable ℂ (fun z => canonicalJacquetFamily (r := r + t + 1) μ (-a) (join l₁ l₂) φ hφ
      (twistExponent (lineFirst q₁ z) (lineSecond (r := r) q₂ z) s) 1) :=
    ((canonicalJacquetFamily_properties (r := r + t + 1) μ (-a) (join l₁ l₂) φ hφ).2.1 1).comp
      (differentiable_twistExponent (differentiable_lineFirst q₁) (differentiable_lineSecond q₂) s)
  have hmem₀ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  set z₁ : ℝ := x₀ + 1 / 2
  have hz₁ : ((z₁ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    simp only [z₁, R]
    linarith
  have hEq : Set.EqOn (fun z => canonicalJacquetFamily (r := r + t + 1) μ (-a) (join l₁ l₂) φ hφ
      (twistExponent (lineFirst q₁ z) (lineSecond (r := r) q₂ z) s) 1)
      (fun z => ∫ X, F z X ∂(columnMeasure μ r t)) (Metric.ball (0 : ℂ) R) := by
    refine (hW.differentiableOn.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hdom.2.analyticOnNhd Metric.isOpen_ball) (convex_ball 0 R).isPreconnected hz₁ ?_
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] z₁, x ∈ Set.Ioo x₀ (x₀ + 1) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by simp only [z₁]; linarith) (by simp only [z₁]; linarith))
    have hfreq : ∃ᶠ x : ℝ in 𝓝[≠] z₁, canonicalJacquetFamily (r := r + t + 1) μ (-a) (join l₁ l₂) φ hφ
        (twistExponent (lineFirst q₁ (x : ℂ)) (lineSecond (r := r) q₂ (x : ℂ)) s) 1 =
          ∫ X, F (x : ℂ) X ∂(columnMeasure μ r t) := by
      refine (hev.mono fun x hx => ?_).frequently
      have hx₀ : 2 * A < x := by have := hx.1; simp only [x₀] at this; linarith
      have hq₁ := lineFirst_mem_chamber q₁ q₂ hx₀
      have hq₂ := lineSecond_mem_chamber (r := r) q₁ q₂ hx₀
      have hQ := twistExponent_mem_chamber hq₁ hq₂ (cross_lt q₁ q₂ (by linarith [hx.1]) hsA)
      exact chamber_identity μ a hφ hq₁ hq₂ hQ
    have htend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] z₁) (𝓝[≠] ((z₁ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      refine eventually_nhdsWithin_of_forall fun x hx => ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      exact fun h => hx (Complex.ofReal_injective h)
    exact htend.frequently hfreq
  refine ⟨?_, ?_⟩
  · have h := hdom.1 0 hmem₀
    simp only [F, lineFirst_zero, lineSecond_zero] at h
    exact h
  · have h := hEq hmem₀
    simp only [F, lineFirst_zero, lineSecond_zero] at h
    exact h

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockContinuation
