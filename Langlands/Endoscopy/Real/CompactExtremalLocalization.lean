import Langlands.Endoscopy.Real.CompactExtremalNormalization
import Langlands.Endoscopy.SimultaneousTransfer

/-! # Localization in a single sheet of the regular compact chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.CompactExtremal

open Filter Topology MeasureTheory SimultaneousTransfer

universe u v w
variable {n : ℕ} {I : Type w} {A B : Tests.{u,v}} {rows : Matching A B}

/-- Local angular measure, the full twisted Weyl determinant, the indices of
    the twisted class and all matching stable classes, and available source tests. -/
structure Patch (rows : Matching A B) (n : ℕ) (I : Type w) where
  μ : Measure (Point n)
  disc : Point n → ℂ
  source : Point n → A.Index
  target : Point n → I → rows.regular
  test : ℕ → A.Test

namespace Patch

variable (p : Patch rows n I)

def mass (j : ℕ) (x : Point n) : ℂ := p.disc x * A.orbital (p.source x) (p.test j)

/-- Unit mass and unit total variation, concentrated on a shrinking neighborhood. -/
def Shrinks (z : Point n) : Prop :=
  (∀ᵐ x ∂p.μ, Regular x) ∧
  (∀ j, Integrable (p.mass j) p.μ ∧ (∫ x, p.mass j x ∂p.μ) = 1 ∧
    (∫ x, ‖p.mass j x‖ ∂p.μ) = 1) ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ᵐ x ∂p.μ, p.mass j x ≠ 0 → dist x z < δ

/-- Only the indicated rational source orbit remains in each transfer row. -/
def Isolates (Δ : Point n → I → ℂ) : Prop :=
  ∀ j, ∀ᵐ x ∂p.μ, ∀ i, rows.row (p.target x i) (p.test j) =
    Δ x i * A.orbital (p.source x) (p.test j)

def TwistedWeyl (N : A.Test →ₗ[ℂ] ℂ) (χ : Point n → ℂ) : Prop :=
  ∀ j, N (p.test j) = ∫ x, p.mass j x * χ x ∂p.μ

/-- Stable Weyl formula in local source coordinates for any matching class `y`.
    `jac` is the norm derivative and `ratio` the full twisted over ordinary determinant. -/
def StableWeyl [Fintype I] (S : B.Q →ₗ[ℂ] ℂ) (jac ratio packet : Point n → I → ℂ) : Prop :=
  ∀ j (y : B.Q), (∀ t : rows.regular, B.eval t.val y = rows.row t (p.test j)) →
    S y = ∫ x, ∑ i, (p.disc x * jac x i / ratio x i) *
      B.eval (p.target x i).val y * packet x i ∂p.μ

def IntegrableWith (φ : Point n → ℂ) : Prop :=
  ∀ j, Integrable (fun x => p.mass j x * φ x) p.μ

theorem limit {z : Point n} {φ : Point n → ℂ} (hs : p.Shrinks z)
    (hc : ContinuousWithinAt φ {x | Regular x} z) (hi : p.IntegrableWith φ) :
    Tendsto (fun j => ∫ x, p.mass j x * φ x ∂p.μ) atTop (𝓝 (φ z)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hclose⟩ := Metric.continuousWithinAt_iff.mp hc (ε / 2) (half_pos he)
  filter_upwards [hs.2.2 δ hd] with j hj
  obtain ⟨hint, hone, hnorm⟩ := hs.2.1 j
  have hconst : (∫ x, p.mass j x * φ z ∂p.μ) = φ z := by
    rw [integral_mul_const, hone, one_mul]
  rw [dist_eq_norm, ← hconst, ← integral_sub (hi j) (hint.mul_const _)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hint.norm.mul_const (ε / 2)) ?_) ?_
  · filter_upwards [hj, hs.1] with x hx hr
    rw [← mul_sub, norm_mul]
    by_cases hzero : p.mass j x = 0
    · simp [hzero]
    · exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using
        (hclose hr (hx hzero)).le) (norm_nonneg _)
  · rw [integral_mul_const, hnorm, one_mul]
    exact half_lt_self he

end Patch

/-- Character density obtained by converting the orbital rows to the source measure. -/
def pullback [Fintype I] (Δ jac ratio packet : Point n → I → ℂ) (x : Point n) : ℂ :=
  ∑ i, (Δ x i * jac x i / ratio x i) * packet x i

/-- Separate input formulas on arbitrarily small regular patches. -/
def LocalizedTransfer [Fintype I] (rows : Matching A B) (N : A.Test →ₗ[ℂ] ℂ)
    (S : B.Q →ₗ[ℂ] ℂ) (χ : Point n → ℂ) (Δ jac ratio packet : Point n → I → ℂ) : Prop :=
  ∀ z, Regular z → ∃ p : Patch rows n I,
    p.Shrinks z ∧ p.Isolates Δ ∧ p.TwistedWeyl N χ ∧ p.StableWeyl S jac ratio packet ∧
    p.IntegrableWith χ ∧ p.IntegrableWith (pullback Δ jac ratio packet)

theorem chartLimits_of_transfer [Fintype I] {N : A.Test →ₗ[ℂ] ℂ} {S : B.Q →ₗ[ℂ] ℂ}
    {χ : Point n → ℂ} {Δ jac ratio packet : Point n → I → ℂ}
    (hl : LocalizedTransfer rows N S χ Δ jac ratio packet)
    (hχ : ContinuousOn χ {x | Regular x})
    (hg : ContinuousOn (pullback Δ jac ratio packet) {x | Regular x})
    {T : A.Q →ₗ[ℂ] B.Q} (hT : rows.IsTransfer T) :
    ChartLimits (LocalFormPair.ofTransfer N S (T.comp A.classOf)) χ
      (pullback Δ jac ratio packet) := by
  intro z hz
  obtain ⟨p, hs, hr, hn, hS, hi, hj⟩ := hl z hz
  refine ⟨p.test, ?_, ?_⟩
  · exact (p.limit hs (hχ z hz) hi).congr (fun j => (hn j).symm)
  · refine (p.limit hs (hg z hz) hj).congr (fun j => ?_)
    change _ = S (T (A.classOf (p.test j)))
    rw [hS j _ (hT (p.test j))]
    apply integral_congr_ae
    filter_upwards [hr j] with x hx
    rw [pullback, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT, hx, Patch.mass]
    simp only [div_eq_mul_inv]
    ring

end Langlands.Endoscopy.Real.CompactExtremal
