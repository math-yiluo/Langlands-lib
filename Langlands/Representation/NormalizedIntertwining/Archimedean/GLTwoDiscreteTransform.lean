import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoPrincipalKFinite
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoLowestTransform
import Langlands.Representation.Archimedean.RealBlockJacquetFunctional
import Langlands.Representation.Archimedean.PrincipalSeriesStability

/-!
# Left Fourier multipliers on `GL_2(ℝ)` and the top weight vector

An operator `T` on functions on `GL_2(ℝ)` is a left Fourier multiplier with symbol `λ` if, on
smooth functions, it preserves smoothness, commutes with right derivatives and is given by
`T f (g) = ∑ₙ λ(n) f̂ₙ(g) / 2π`, where `f̂ₙ(g) = ∫₀^{2π} f(r(θ) g) e^{-inθ} dθ`. For a complex
character datum `d` this module compares such multipliers on the principal series vector
`P_m` and on the lowest weight vector `E` of weight `k = m + 1`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Operator
open MeasureTheory Complex

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.GLTwoDiscreteTransform

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.GLTwoHolomorphic
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestVector
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestExpansion
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestTransform
open Langlands.NormalizedIntertwining.Archimedean.GLTwoWeightVectors
open Langlands.NormalizedIntertwining.Archimedean.GLTwoPrincipalKFinite
open Langlands.Archimedean.RealBlockFourierFinite

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "GL2" => Langlands.GeneralLinear 2 ℝ

/-! ## Smooth functions and iterated derivatives along `E₁₂` -/

theorem contMDiff_smul {f : GL2 → ℂ} (hf : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f) (c : ℂ) :
    ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (c • f) :=
  ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hf

theorem contMDiff_iterE12 {f : GL2 → ℂ} (hf : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f) :
    ∀ n, ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (iterE12 f n)
  | 0 => hf
  | n + 1 => by
    rw [iterE12_succ]
    exact contMDiff_rightDerivative (contMDiff_iterE12 hf n) e12

theorem iterE12_add {f₁ f₂ : GL2 → ℂ} (h₁ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f₁)
    (h₂ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f₂) :
    ∀ n, iterE12 (f₁ + f₂) n = iterE12 f₁ n + iterE12 f₂ n
  | 0 => rfl
  | n + 1 => by
    rw [iterE12_succ, iterE12_succ, iterE12_succ, iterE12_add h₁ h₂ n,
      rightDerivative_add (contMDiff_iterE12 h₁ n) (contMDiff_iterE12 h₂ n)]

theorem iterE12_smul {f : GL2 → ℂ} (hf : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f) (c : ℂ) :
    ∀ n, iterE12 (c • f) n = c • iterE12 f n
  | 0 => rfl
  | n + 1 => by
    rw [iterE12_succ, iterE12_succ, iterE12_smul hf c n,
      rightDerivative_smul (contMDiff_iterE12 hf n)]

theorem iterE12_succ' (f : GL2 → ℂ) (n : ℕ) :
    iterE12 f (n + 1) = iterE12 (rightDerivative (matrixModel ℝ 2) e12 f) n :=
  Function.iterate_succ_apply _ _ _

/-! ## Left Fourier multipliers -/

/-- `T` is a left Fourier multiplier with symbol `λ` on smooth functions. -/
structure IsFourierMultiplier (lam : ℤ → ℂ) (T : (GL2 → ℂ) → GL2 → ℂ) : Prop where
  smooth : ∀ f, ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (T f)
  deriv : ∀ f, ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f → ∀ X : M2,
    rightDerivative (matrixModel ℝ 2) X (T f) = T (rightDerivative (matrixModel ℝ 2) X f)
  hasSum : ∀ f, ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f → ∀ g : GL2,
    HasSum (fun n => lam n * blockFourierCoefficient 2 0 n f g / (2 * Real.pi)) (T f g)

namespace IsFourierMultiplier

variable {lam : ℤ → ℂ} {T : (GL2 → ℂ) → GL2 → ℂ} (hT : IsFourierMultiplier lam T)
include hT

theorem map_add {f₁ f₂ : GL2 → ℂ} (h₁ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f₁)
    (h₂ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f₂) : T (f₁ + f₂) = T f₁ + T f₂ := by
  funext g
  refine (hT.hasSum _ (h₁.add h₂) g).unique ?_
  convert (hT.hasSum _ h₁ g).add (hT.hasSum _ h₂ g) using 1
  funext n
  rw [RealBlockJacquet.blockFourierCoefficient_add 0 n h₁.continuous h₂.continuous]
  ring

theorem map_smul {f : GL2 → ℂ} (hf : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f) (c : ℂ) :
    T (c • f) = c • T f := by
  funext g
  refine (hT.hasSum _ (contMDiff_smul hf c) g).unique ?_
  convert (hT.hasSum _ hf g).mul_left c using 1
  funext n
  rw [RealBlockJacquet.blockFourierCoefficient_smul]
  ring

theorem map_lin3 {f₁ f₂ f₃ : GL2 → ℂ} (h₁ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f₁)
    (h₂ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f₂)
    (h₃ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f₃) (α a b c : ℂ) :
    T (α • (a • f₁ + b • f₂ + c • f₃)) = α • (a • T f₁ + b • T f₂ + c • T f₃) := by
  have s₁ := contMDiff_smul h₁ a
  have s₂ := contMDiff_smul h₂ b
  have s₃ := contMDiff_smul h₃ c
  rw [hT.map_smul ((s₁.add s₂).add s₃), hT.map_add (s₁.add s₂) s₃, hT.map_add s₁ s₂,
    hT.map_smul h₁, hT.map_smul h₂, hT.map_smul h₃]

theorem iterE12_eq {f : GL2 → ℂ} (hf : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f) :
    ∀ n, iterE12 (T f) n = T (iterE12 f n)
  | 0 => rfl
  | n + 1 => by
    rw [iterE12_succ, iterE12_succ, iterE12_eq hf n, hT.deriv _ (contMDiff_iterE12 hf n)]

/-- `f ↦ T(R(E₁₂)ⁿ f)(g₀)` on a combination of three smooth functions. -/
theorem iterE12_lin3 {f₁ f₂ f₃ : GL2 → ℂ} (h₁ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f₁)
    (h₂ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f₂)
    (h₃ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f₃) (α a b c : ℂ) (n : ℕ) (g₀ : GL2) :
    T (iterE12 (α • (a • f₁ + b • f₂ + c • f₃)) n) g₀ =
      α * (a * T (iterE12 f₁ n) g₀ + b * T (iterE12 f₂ n) g₀ + c * T (iterE12 f₃ n) g₀) := by
  have s₁ := contMDiff_smul h₁ a
  have s₂ := contMDiff_smul h₂ b
  have s₃ := contMDiff_smul h₃ c
  rw [iterE12_smul ((s₁.add s₂).add s₃), iterE12_add (s₁.add s₂) s₃, iterE12_add s₁ s₂,
    iterE12_smul h₁, iterE12_smul h₂, iterE12_smul h₃,
    hT.map_lin3 (contMDiff_iterE12 h₁ n) (contMDiff_iterE12 h₂ n) (contMDiff_iterE12 h₃ n)]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]

omit hT in
theorem two_pi_ne_zero : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- At the identity, `T w_{a,q,u,v} (1) = λ(v - u)`. -/
theorem weightVector_one (a : ℂ) (q : ℕ) (u v : ℤ) :
    T (weightVector a q u v) 1 = lam (v - u) := by
  have hs := hT.hasSum _ (contMDiff_weightVector a q u v) 1
  have key : (fun n => lam n * blockFourierCoefficient 2 0 n (weightVector a q u v) 1 /
      (2 * Real.pi)) = fun n => if n = v - u then lam (v - u) else 0 := by
    funext n
    rw [blockFourierCoefficient_weightVector_one]
    by_cases hn : n = v - u
    · subst hn
      simp only [↓reduceIte]
      field_simp [two_pi_ne_zero]
    · have hn' : ¬ _ = n := fun h => hn h.symm
      simp only [hn, hn', ↓reduceIte]
      simp
  rw [key] at hs
  exact hs.unique (hasSum_ite_eq _ _)

/-- At `ε = diag(-1, 1)`, `T w_{a,q,u,v} (ε) = (-1)^q λ(u - v)`. -/
theorem weightVector_epsUnit (a : ℂ) (q : ℕ) (u v : ℤ) :
    T (weightVector a q u v) epsUnit = (-1) ^ q * lam (u - v) := by
  have hs := hT.hasSum _ (contMDiff_weightVector a q u v) epsUnit
  have key : (fun n => lam n * blockFourierCoefficient 2 0 n (weightVector a q u v) epsUnit /
      (2 * Real.pi)) = fun n => if n = u - v then (-1) ^ q * lam (u - v) else 0 := by
    funext n
    rw [blockFourierCoefficient_weightVector_epsUnit]
    by_cases hn : n = u - v
    · subst hn
      simp only [↓reduceIte]
      field_simp [two_pi_ne_zero]
    · have hn' : ¬ _ = n := fun h => hn h.symm
      simp only [hn, hn', ↓reduceIte]
      simp
  rw [key] at hs
  exact hs.unique (hasSum_ite_eq _ _)

/-- If `λ` vanishes on `|n| ≤ u + v`, then `T w_{a,q,u,v} = 0` for `u, v ≥ 0`. -/
theorem weightVector_eq_zero (a : ℂ) (q u v : ℕ)
    (hlam : ∀ n : ℤ, |n| ≤ ((u + v : ℕ) : ℤ) → lam n = 0) :
    T (weightVector a q u v) = 0 := by
  funext g
  have hs := hT.hasSum _ (contMDiff_weightVector a q u v) g
  have key : (fun n => lam n * blockFourierCoefficient 2 0 n (weightVector a q u v) g /
      (2 * Real.pi)) = fun _ => 0 := by
    funext n
    rcases le_or_gt |n| ((u + v : ℕ) : ℤ) with hn | hn
    · rw [hlam n hn]
      simp
    · rw [blockFourierCoefficient_weightVector_eq_zero a q u v hn g]
      simp
  rw [key] at hs
  exact hs.unique hasSum_zero

/-- If `f(x y) = c f(x)` for all `x`, then `T f (g y) = c T f (g)`. -/
theorem map_mul_right {f : GL2 → ℂ} (hf : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f) {y : GL2}
    {c : ℂ} (hc : ∀ x, f (x * y) = c * f x) (g : GL2) : T f (g * y) = c * T f g := by
  refine (hT.hasSum _ hf (g * y)).unique ?_
  convert (hT.hasSum _ hf g).mul_left c using 1
  funext n
  have h : blockFourierCoefficient 2 0 n f (g * y) = c * blockFourierCoefficient 2 0 n f g := by
    rw [blockFourierCoefficient_eq_coeff, blockFourierCoefficient_eq_coeff, coeff, coeff,
      ← intervalIntegral.integral_const_mul]
    congr 1
    funext θ
    rw [← mul_assoc, hc, mul_assoc]
  rw [h]
  ring

end IsFourierMultiplier

/-! ## The principal series family `P_j` and the lowest weight family `Q_i` -/

/-- `P_j = |det|^{t - 3k/2 + 1} det^k β^{m - 1 - j} β̄^j` with `k = m + 1`; right weight
`2j - m + 1`. -/
def hiP (t : ℂ) (m : ℕ) (j : ℤ) : GL2 → ℂ :=
  weightVector (t - 3 * ((m + 1 : ℕ) : ℂ) / 2 + 1) (m + 1) ((m : ℤ) - 1 - j) j

theorem psVector_eq_hiP (d : ComplexCharacterData) (j : ℤ) :
    psVector d j = hiP d.exponent d.weight.natAbs j := rfl

theorem contMDiff_hiP (t : ℂ) (m : ℕ) (j : ℤ) :
    ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (hiP t m j) :=
  contMDiff_weightVector _ _ _ _

/-- `Q_i = |det|^{t - k/2} det^k β^{-k-i} β̄^i` with `k = m + 1`; right weight `k + 2i`. -/
def lowQ (t : ℂ) (m : ℕ) (i : ℤ) : GL2 → ℂ :=
  weightVector (t - ((m + 1 : ℕ) : ℂ) / 2) (m + 1) (-((m + 1 : ℕ) : ℤ) - i) i

theorem contMDiff_lowQ (t : ℂ) (m : ℕ) (i : ℤ) :
    ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (lowQ t m i) :=
  contMDiff_weightVector _ _ _ _

theorem lowQ_zero (t : ℂ) (m : ℕ) : lowQ t m 0 = lowestVector t (m + 1) := by
  rw [lowestVector_eq_weightVector, lowQ, sub_zero]

/-- `Q'_j = C(j, m) Q_{j - m}`, of the same right weight `2j - m + 1` as `P_j`. -/
def binQ (t : ℂ) (m j : ℕ) : GL2 → ℂ :=
  ((j.choose m : ℕ) : ℂ) • lowQ t m ((j : ℤ) - m)

theorem contMDiff_binQ (t : ℂ) (m j : ℕ) :
    ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (binQ t m j) :=
  contMDiff_smul (contMDiff_lowQ t m _) _

theorem binQ_self (t : ℂ) (m : ℕ) : binQ t m m = lowestVector t (m + 1) := by
  rw [binQ, Nat.choose_self, sub_self, lowQ_zero, Nat.cast_one, one_smul]

/-! ## Tridiagonal action of `E₁₂` -/

theorem rightDerivative_e12_hiP (t : ℂ) (m : ℕ) (j : ℤ) :
    rightDerivative (matrixModel ℝ 2) e12 (hiP t m j) =
      (2 * I)⁻¹ • (((m : ℂ) - 1 - j) • hiP t m (j + 1) + (2 * (j : ℂ) - m + 1) • hiP t m j +
        (-(j : ℂ)) • hiP t m (j - 1)) := by
  have e1 : (m : ℤ) - 1 - j - 1 = (m : ℤ) - 1 - (j + 1) := by ring
  have e2 : (m : ℤ) - 1 - j + 1 = (m : ℤ) - 1 - (j - 1) := by ring
  unfold hiP
  rw [rightDerivative_e12_weightVector, e1, e2]
  funext g
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  push_cast
  ring

theorem rightDerivative_e12_lowQ (t : ℂ) (m : ℕ) (i : ℤ) :
    rightDerivative (matrixModel ℝ 2) e12 (lowQ t m i) =
      (2 * I)⁻¹ • ((-(m : ℂ) - 1 - i) • lowQ t m (i + 1) + (2 * (i : ℂ) + m + 1) • lowQ t m i +
        (-(i : ℂ)) • lowQ t m (i - 1)) := by
  have e1 : -((m + 1 : ℕ) : ℤ) - i - 1 = -((m + 1 : ℕ) : ℤ) - (i + 1) := by ring
  have e2 : -((m + 1 : ℕ) : ℤ) - i + 1 = -((m + 1 : ℕ) : ℤ) - (i - 1) := by ring
  unfold lowQ
  rw [rightDerivative_e12_weightVector, e1, e2]
  funext g
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  push_cast
  ring

/-- `C(n, m) (n + 1) = C(n + 1, m) (n + 1 - m)` in `ℂ`. -/
theorem choose_mul_succ_cast (n m : ℕ) :
    ((n.choose m : ℕ) : ℂ) * ((n : ℂ) + 1) = ((n + 1).choose m : ℕ) * ((n : ℂ) + 1 - m) := by
  rcases le_or_gt m (n + 1) with h | h
  · have h' := congrArg (fun x : ℕ => (x : ℂ)) (Nat.choose_mul_succ_eq n m)
    simp only [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at h'
    exact h'
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < m), Nat.choose_eq_zero_of_lt h]
    simp

/-- `Q'_j` obeys the same tridiagonal recursion under `E₁₂` as `P_j`. -/
theorem rightDerivative_e12_binQ (t : ℂ) (m j : ℕ) :
    rightDerivative (matrixModel ℝ 2) e12 (binQ t m j) =
      (2 * I)⁻¹ • (((m : ℂ) - 1 - j) • binQ t m (j + 1) + (2 * (j : ℂ) - m + 1) • binQ t m j +
        (-(j : ℂ)) • binQ t m (j - 1)) := by
  unfold binQ
  rw [rightDerivative_smul (contMDiff_lowQ t m _), rightDerivative_e12_lowQ]
  funext g
  have e1 : ((j : ℤ) - m + 1) = (((j + 1 : ℕ) : ℤ) - m) := by push_cast; ring
  rw [e1]
  have id1 := choose_mul_succ_cast j m
  have id3 : ((j.choose m : ℕ) : ℂ) * (-((((j : ℤ) - m : ℤ)) : ℂ)) *
        lowQ t m ((j : ℤ) - m - 1) g =
      (-(j : ℂ)) * ((((j - 1).choose m : ℕ) : ℂ) * lowQ t m (((j - 1 : ℕ) : ℤ) - m) g) := by
    rcases j with _ | j
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp
      · rw [Nat.choose_eq_zero_of_lt hm]
        simp
    · have e3 : ((j + 1 : ℕ) : ℤ) - m - 1 = ((j + 1 - 1 : ℕ) : ℤ) - m := by push_cast; omega
      rw [e3, Nat.add_sub_cancel]
      have h := choose_mul_succ_cast j m
      push_cast at h ⊢
      linear_combination (lowQ t m ((j : ℤ) - m) g) * h
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  push_cast at id1 id3 ⊢
  linear_combination (2 * I)⁻¹ * (-(lowQ t m ((j : ℤ) + 1 - m) g) * id1 + id3)

/-! ## The lifted multiplier -/

/-- `λ(n) = C((|n| + m - 1)/2, m) μ(n)`. -/
def liftMult (m : ℕ) (μ : ℤ → ℂ) (n : ℤ) : ℂ :=
  ((((|n| + m - 1) / 2).toNat.choose m : ℕ) : ℂ) * μ n

theorem liftMult_mode (m : ℕ) (μ : ℤ → ℂ) (j : ℕ) {n : ℤ}
    (hn : |n| = |2 * (j : ℤ) - m + 1|) : liftMult m μ n = ((j.choose m : ℕ) : ℂ) * μ n := by
  unfold liftMult
  rw [hn]
  rcases le_or_gt (m : ℤ) (2 * j + 1) with h | h
  · rw [abs_of_nonneg (by omega), show (2 * (j : ℤ) - m + 1 + m - 1) / 2 = j by omega,
      Int.toNat_natCast]
  · rw [abs_of_neg (by omega),
      show (-(2 * (j : ℤ) - m + 1) + m - 1) / 2 = ((m - 1 - j : ℕ) : ℤ) by omega,
      Int.toNat_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

theorem liftMult_eq_zero (m : ℕ) (μ : ℤ → ℂ) {n : ℤ} (hn : |n| ≤ (m : ℤ) - 1) :
    liftMult m μ n = 0 := by
  unfold liftMult
  have := abs_nonneg n
  rw [Nat.choose_eq_zero_of_lt, Nat.cast_zero, zero_mul]
  omega


/-! ## Holomorphy, central character and right weight of `T f` -/

namespace IsFourierMultiplier

variable {lam : ℤ → ℂ} {T : (GL2 → ℂ) → GL2 → ℂ} (hT : IsFourierMultiplier lam T)
include hT

theorem map_zero : T 0 = 0 := by
  have h := hT.map_smul (f := 0) contMDiff_const 0
  rwa [zero_smul, zero_smul] at h

/-- If `2 R(E₁₁) f + 2i R(E₁₂) f = μ₀ f - h` and `T h = 0`, then `T f` is holomorphic of
eigenvalue `μ₀`. -/
theorem isHoloEigen {f h : GL2 → ℂ} (hf : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f)
    (hh : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ h) (hTh : T h = 0) {μ₀ : ℂ}
    (hfh : ∀ g, 2 * rightDerivative (matrixModel ℝ 2) e11 f g +
      2 * I * rightDerivative (matrixModel ℝ 2) e12 f g = μ₀ * f g - h g) :
    IsHoloEigen μ₀ (T f) := by
  have h11 := contMDiff_rightDerivative hf e11
  have h12 := contMDiff_rightDerivative hf e12
  have key : (2 : ℂ) • rightDerivative (matrixModel ℝ 2) e11 f +
      (2 * I) • rightDerivative (matrixModel ℝ 2) e12 f = μ₀ • f + (-1 : ℂ) • h := by
    funext g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfh]
    ring
  have hk := congrArg T key
  rw [hT.map_add (contMDiff_smul h11 _) (contMDiff_smul h12 _), hT.map_smul h11,
    hT.map_smul h12, hT.map_add (contMDiff_smul hf _) (contMDiff_smul hh _), hT.map_smul hf,
    hT.map_smul hh, hTh] at hk
  intro g
  have hg := congrFun hk g
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero] at hg
  rw [hT.deriv f hf, hT.deriv f hf, hg]

theorem central {f : GL2 → ℂ} (hf : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f) {c : ℂ}
    (hc : ∀ g, rightDerivative (matrixModel ℝ 2) 1 f g = c * f g) (g : GL2) :
    rightDerivative (matrixModel ℝ 2) 1 (T f) g = c * T f g := by
  have key : rightDerivative (matrixModel ℝ 2) 1 f = c • f := funext fun g => by
    rw [hc]
    rfl
  rw [hT.deriv f hf, key, hT.map_smul hf]
  rfl

end IsFourierMultiplier

/-! ## Comparison of `P_j` and `Q'_j` -/

section Comparison

variable {m : ℕ} {μ : ℤ → ℂ} {T T' : (GL2 → ℂ) → GL2 → ℂ}

/-- `T(R(E₁₂)ⁿ P_j)` and `T'(R(E₁₂)ⁿ Q'_j)` agree at `1` and at `ε`, when `T` has symbol
`liftMult m μ` and `T'` has symbol `μ`. -/
theorem iterE12_hiP_binQ (t : ℂ) (hT : IsFourierMultiplier (liftMult m μ) T)
    (hT' : IsFourierMultiplier μ T') {g₀ : GL2} (hg₀ : g₀ = 1 ∨ g₀ = epsUnit) (n : ℕ) :
    ∀ j : ℕ, T (iterE12 (hiP t m j) n) g₀ = T' (iterE12 (binQ t m j) n) g₀ := by
  induction n with
  | zero =>
    intro j
    show T (hiP t m j) g₀ = T' (binQ t m j) g₀
    rw [binQ, hT'.map_smul (contMDiff_lowQ t m _), Pi.smul_apply, smul_eq_mul, hiP, lowQ]
    rcases hg₀ with rfl | rfl
    · rw [hT.weightVector_one, hT'.weightVector_one,
        liftMult_mode m μ j (by congr 1; ring),
        show ((j : ℤ) - m) - (-((m + 1 : ℕ) : ℤ) - ((j : ℤ) - m)) = (j : ℤ) - ((m : ℤ) - 1 - j) by
          push_cast; ring]
    · rw [hT.weightVector_epsUnit, hT'.weightVector_epsUnit,
        liftMult_mode m μ j (by rw [← abs_neg]; congr 1; ring),
        show (-((m + 1 : ℕ) : ℤ) - ((j : ℤ) - m)) - ((j : ℤ) - m) = ((m : ℤ) - 1 - j) - j by
          push_cast; ring]
      ring
  | succ n ih =>
    intro j
    rw [iterE12_succ', iterE12_succ', rightDerivative_e12_hiP, rightDerivative_e12_binQ,
      hT.iterE12_lin3 (contMDiff_hiP _ _ _) (contMDiff_hiP _ _ _) (contMDiff_hiP _ _ _),
      hT'.iterE12_lin3 (contMDiff_binQ _ _ _) (contMDiff_binQ _ _ _) (contMDiff_binQ _ _ _)]
    have h1 := ih (j + 1)
    have h2 := ih j
    have h3 : (-(j : ℂ)) * T (iterE12 (hiP t m ((j : ℤ) - 1)) n) g₀ =
        (-(j : ℂ)) * T' (iterE12 (binQ t m (j - 1)) n) g₀ := by
      rcases j with _ | j
      · simp
      · rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring, Nat.add_sub_cancel, ih j]
    push_cast at h1 ⊢
    rw [h1, h2, h3]

/-! ## A uniqueness criterion -/

theorem rightDerivative_mul_left_apply (ψ : GL2 → ℂ) (y : GL2) (X : M2) (g : GL2) :
    rightDerivative (matrixModel ℝ 2) X (fun x => ψ (y * x)) g =
      rightDerivative (matrixModel ℝ 2) X ψ (y * g) := by
  have e : (fun h => ψ (y * g * h)) = fun h => ψ (y * (g * h)) :=
    funext fun h => by rw [mul_assoc]
  simp only [rightDerivative]
  rw [e]
  rfl

theorem iterE12_mul_left (ψ : GL2 → ℂ) (y : GL2) :
    ∀ n, iterE12 (fun x => ψ (y * x)) n = fun x => iterE12 ψ n (y * x)
  | 0 => rfl
  | n + 1 => by
    rw [iterE12_succ, iterE12_succ, iterE12_mul_left ψ y n]
    funext g
    exact rightDerivative_mul_left_apply _ y e12 g

/-- A holomorphic function with a central character and a right weight vanishes on
`det > 0` if all its `E₁₂`-derivatives vanish at `1`. -/
theorem eq_zero_of_det_pos {ψ : GL2 → ℂ} {μ₀ c : ℂ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ) (hholo : IsHoloEigen μ₀ ψ)
    (hcent : ∀ g, rightDerivative (matrixModel ℝ 2) 1 ψ g = c * ψ g)
    (hrot : ∀ g θ, ∃ c' : ℂ, ψ (g * blockRotation 2 0 θ) = c' * ψ g)
    (h1 : ∀ n, iterE12 ψ n 1 = 0) (g : GL2) (hg : 0 < (g : M2).det) : ψ g = 0 := by
  obtain ⟨z, hz, s, θ, rfl⟩ := exists_iwasawa g hg
  obtain ⟨c', hc'⟩ := hrot (iw z * posScalar s) θ
  rw [hc', central_ode hψ hcent, eq_zero_of_iterE12_one hψ hholo h1 hz, mul_zero, mul_zero]

/-- A holomorphic function with a central character and a right weight vanishes if all its
`E₁₂`-derivatives vanish at `1` and at `ε`. -/
theorem eq_zero_of_iterE12 {ψ : GL2 → ℂ} {μ₀ c : ℂ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ) (hholo : IsHoloEigen μ₀ ψ)
    (hcent : ∀ g, rightDerivative (matrixModel ℝ 2) 1 ψ g = c * ψ g)
    (hrot : ∀ g θ, ∃ c' : ℂ, ψ (g * blockRotation 2 0 θ) = c' * ψ g)
    (h1 : ∀ n, iterE12 ψ n 1 = 0) (hε : ∀ n, iterE12 ψ n epsUnit = 0) : ψ = 0 := by
  funext g
  rcases lt_or_gt_of_ne (det_ne_zero g) with hg | hg
  · have hψ' : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (fun x => ψ (epsUnit * x)) :=
      hψ.comp contMDiff_mul_left
    have key := eq_zero_of_det_pos (ψ := fun x => ψ (epsUnit * x)) (μ₀ := μ₀) (c := c) hψ'
      (fun g => by
        rw [rightDerivative_mul_left_apply, rightDerivative_mul_left_apply]
        exact hholo _)
      (fun g => by
        rw [rightDerivative_mul_left_apply]
        exact hcent _)
      (fun g θ => by
        obtain ⟨c', hc'⟩ := hrot (epsUnit * g) θ
        exact ⟨c', by simp only [← mul_assoc, hc']⟩)
      (fun n => by
        rw [iterE12_mul_left]
        simp only [mul_one]
        exact hε n)
      (epsUnit * g) (by rw [det_epsUnit_mul]; linarith)
    simpa [← mul_assoc, epsUnit_mul_self] using key
  · exact eq_zero_of_det_pos hψ hholo hcent hrot h1 g hg

/-- Two functions with the same holomorphy eigenvalue, central character and right weight
coincide if their `E₁₂`-derivatives agree at `1` and at `ε`. -/
theorem eq_of_iterE12 {ψ₁ ψ₂ : GL2 → ℂ} {μ₀ c : ℂ} {κ : ℝ → ℂ}
    (hs₁ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ₁)
    (hs₂ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ₂)
    (hholo₁ : IsHoloEigen μ₀ ψ₁) (hholo₂ : IsHoloEigen μ₀ ψ₂)
    (hc₁ : ∀ g, rightDerivative (matrixModel ℝ 2) 1 ψ₁ g = c * ψ₁ g)
    (hc₂ : ∀ g, rightDerivative (matrixModel ℝ 2) 1 ψ₂ g = c * ψ₂ g)
    (hr₁ : ∀ g θ, ψ₁ (g * blockRotation 2 0 θ) = κ θ * ψ₁ g)
    (hr₂ : ∀ g θ, ψ₂ (g * blockRotation 2 0 θ) = κ θ * ψ₂ g)
    (h1 : ∀ n, iterE12 ψ₁ n 1 = iterE12 ψ₂ n 1)
    (hε : ∀ n, iterE12 ψ₁ n epsUnit = iterE12 ψ₂ n epsUnit) : ψ₁ = ψ₂ := by
  have hs₂' := contMDiff_smul hs₂ (-1)
  have hR : ∀ X g, rightDerivative (matrixModel ℝ 2) X (ψ₁ + (-1 : ℂ) • ψ₂) g =
      rightDerivative (matrixModel ℝ 2) X ψ₁ g - rightDerivative (matrixModel ℝ 2) X ψ₂ g := by
    intro X g
    rw [rightDerivative_add hs₁ hs₂', rightDerivative_smul hs₂]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hz := eq_zero_of_iterE12 (hs₁.add hs₂') (μ₀ := μ₀) (c := c)
    (fun g => by
      rw [hR, hR]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hholo₁ g - hholo₂ g)
    (fun g => by
      rw [hR]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hc₁ g - hc₂ g)
    (fun g θ => ⟨κ θ, by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hr₁, hr₂]
      ring⟩)
    (fun n => by
      rw [iterE12_add hs₁ hs₂', iterE12_smul hs₂]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1 n]
      ring)
    (fun n => by
      rw [iterE12_add hs₁ hs₂', iterE12_smul hs₂]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hε n]
      ring)
  funext g
  have := congrFun hz g
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  linear_combination this

/-! ## The top vector `P_m` and the lowest weight vector -/

/-- If `T` has symbol `liftMult m μ` and `T'` has symbol `μ`, then `T P_m = T' E` for the lowest
weight vector `E` of weight `m + 1`. -/
theorem hiP_eq_lowestVector (t : ℂ) (hT : IsFourierMultiplier (liftMult m μ) T)
    (hT' : IsFourierMultiplier μ T') : T (hiP t m m) = T' (lowestVector t (m + 1)) := by
  have hP := contMDiff_hiP t m m
  have hE := contMDiff_lowestVector t (m + 1)
  -- `T P_{m-1} = 0`
  have hTh : T ((2 * (m : ℂ)) • hiP t m ((m : ℤ) - 1)) = 0 := by
    rw [hT.map_smul (contMDiff_hiP _ _ _)]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    · have e : hiP t m ((m : ℤ) - 1) = weightVector (t - 3 * ((m + 1 : ℕ) : ℂ) / 2 + 1) (m + 1)
          ((0 : ℕ) : ℤ) ((m - 1 : ℕ) : ℤ) := by
        unfold hiP
        congr 1 <;> omega
      rw [e, hT.weightVector_eq_zero _ _ 0 (m - 1)
        (fun n hn => liftMult_eq_zero m μ (by omega)), smul_zero]
  have hholoP : ∀ g, 2 * rightDerivative (matrixModel ℝ 2) e11 (hiP t m m) g +
      2 * I * rightDerivative (matrixModel ℝ 2) e12 (hiP t m m) g =
        (2 * t + ((m + 1 : ℕ) : ℂ)) * hiP t m m g -
          ((2 * (m : ℂ)) • hiP t m ((m : ℤ) - 1)) g := by
    intro g
    unfold hiP
    rw [holo_weightVector, Pi.smul_apply, smul_eq_mul,
      show (m : ℤ) - 1 - (m : ℤ) + 1 = (m : ℤ) - 1 - ((m : ℤ) - 1) by ring]
    push_cast
    ring
  have hholoE : ∀ g, 2 * rightDerivative (matrixModel ℝ 2) e11 (lowestVector t (m + 1)) g +
      2 * I * rightDerivative (matrixModel ℝ 2) e12 (lowestVector t (m + 1)) g =
        (2 * t + ((m + 1 : ℕ) : ℂ)) * lowestVector t (m + 1) g - (0 : GL2 → ℂ) g := by
    intro g
    rw [isHoloEigen_lowestVector t (m + 1) g, Pi.zero_apply, sub_zero]
  have hcP : ∀ g, rightDerivative (matrixModel ℝ 2) 1 (hiP t m m) g = 2 * t * hiP t m m g := by
    intro g
    unfold hiP
    rw [rightDerivative_one_weightVector]
    push_cast
    ring
  refine eq_of_iterE12 (hT.smooth _ hP) (hT'.smooth _ hE)
    (hT.isHoloEigen hP (contMDiff_smul (contMDiff_hiP _ _ _) _) hTh hholoP)
    (hT'.isHoloEigen hE contMDiff_const hT'.map_zero hholoE)
    (hT.central hP hcP) (hT'.central hE (rightDerivative_one_lowestVector t (m + 1)))
    (κ := fun θ => Complex.exp (((m + 1 : ℕ) : ℂ) * θ * I))
    (fun g θ => hT.map_mul_right hP (fun x => by
      unfold hiP
      rw [weightVector_mul_rot]
      push_cast
      ring_nf) g)
    (fun g θ => hT'.map_mul_right hE (fun x => lowestVector_mul_rot t (m + 1) θ x) g)
    (fun n => ?_) (fun n => ?_)
  · rw [hT.iterE12_eq hP, hT'.iterE12_eq hE, ← binQ_self]
    exact iterE12_hiP_binQ t hT hT' (Or.inl rfl) n m
  · rw [hT.iterE12_eq hP, hT'.iterE12_eq hE, ← binQ_self]
    exact iterE12_hiP_binQ t hT hT' (Or.inr rfl) n m

end Comparison

end Langlands.NormalizedIntertwining.Archimedean.GLTwoDiscreteTransform
