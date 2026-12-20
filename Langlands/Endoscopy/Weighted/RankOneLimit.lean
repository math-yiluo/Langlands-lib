import Langlands.Analysis.Local.PolynomialZeroSet
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! # Leading polynomial coefficients in a rank one orbital chart -/

noncomputable section
open Filter Topology MeasureTheory

namespace Langlands.Endoscopy.Weighted.Unramified.RankOne

universe u v w t

variable {F : Type u} [Field F] {κ : Type} {n : ℕ}

/-- `N` is the denominator exponent in the parameter `t - 1`.
The numerator first has a nonzero coefficient at degree `N - d`. -/
def Order (P : κ → Polynomial (MvPolynomial (Fin n) F)) (N d : ℕ) : Prop :=
  d ≤ N ∧ (∀ k i, i < N - d → (P k).coeff i = 0) ∧ ∃ k, (P k).coeff (N - d) ≠ 0

def leading (P : κ → Polynomial (MvPolynomial (Fin n) F)) (N d : ℕ)
    (z : Fin n → F) (k : κ) : F := MvPolynomial.eval z ((P k).coeff (N - d))

/-- A nonvanishing component through the denominator degree suffices for
existence of a nonnegative pole order. -/
def OrderStatement : Prop :=
  ∀ (F : Type u) [Field F] (κ : Type) (n N : ℕ) (P : κ → Polynomial (MvPolynomial (Fin n) F)),
    (∃ k i, i ≤ N ∧ (P k).coeff i ≠ 0) → ∃! d, Order P N d

/-- Correct with the symmetric character difference, including the unit
factor coming from the local parameter. -/
def VectorLimitStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [CharZero F] (κ : Type) [Fintype κ]
    (n N d : ℕ) (P : κ → Polynomial (MvPolynomial (Fin n) F)), Order P N d →
    ∀ (T : Type t) (l : Filter T) (χ u : T → F) (c : F) (v : T → κ → F) (z : Fin n → F),
    Tendsto χ l (𝓝 1) → (∀ᶠ b in l, χ b ≠ 1) → Tendsto u l (𝓝 c) → c ≠ 0 →
    (∀ᶠ b in l, ∀ k, (χ b - 1) ^ N * u b * v b k =
      (P k).eval₂ (MvPolynomial.eval z) (χ b - 1)) →
    Tendsto (fun b => (χ b - (χ b)⁻¹) ^ d • v b) l
      (𝓝 (((2 : F) ^ d / c) • leading P N d z))

/-- Polynomial numerators may vary with the Levi orbit coordinate. Only
the leading coefficient's nonvanishing event needs joint measurability. -/
def PolynomialRatio {T : Type t} {X : Type v} [MeasurableSpace X] {Y : Type w}
    [MeasurableSpace Y] (F : Type u) [NontriviallyNormedField F] [MeasurableSpace F]
    (l : Filter T) (μ : Measure X) (ν : Measure Y) (χ : T → F) (d : ℕ) (s : ℝ)
    (h : T → X × Y → ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (n N : ℕ) (η : Measure F) (_ : SigmaFinite η)
    (_ : NullSingletonClass η) (z : X → Y → Fin n → F)
    (P : X → κ → Polynomial (MvPolynomial (Fin n) F)),
    (∀ᵐ x ∂μ, QuasiMeasurePreserving (z x) ν (Measure.pi fun _ : Fin n => η) ∧ Order (P x) N d) ∧
    MeasurableSet {p : X × Y | leading (P p.1) N d (z p.1 p.2) ≠ 0} ∧
    ∀ᵐ p ∂μ.prod ν, ∃ (u : T → F) (c : F) (v : T → κ → F),
      Tendsto u l (𝓝 c) ∧ c ≠ 0 ∧ ∀ᶠ b in l,
        (∀ k, (χ b - 1) ^ N * u b * v b k =
          (P p.1 k).eval₂ (MvPolynomial.eval (z p.1 p.2)) (χ b - 1)) ∧
        h b p = ‖(χ b - (χ b)⁻¹) ^ d • v b‖ ^ s

/-- The exponent in an adjacent height ratio may have either sign. -/
def RatioLimitStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [CharZero F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] (T : Type t) (l : Filter T)
    (X : Type v) [MeasurableSpace X] (Y : Type w) [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν] (χ : T → F) (d : ℕ)
    (s : ℝ) (h : T → X × Y → ℝ), Tendsto χ l (𝓝 1) → (∀ᶠ b in l, χ b ≠ 1) →
    PolynomialRatio F l μ ν χ d s h →
      ∀ᵐ p ∂μ.prod ν, ∃ c : ℝ, 0 < c ∧ Tendsto (fun b => h b p) l (𝓝 c)

def RankOneLimitStatement : Prop :=
  OrderStatement.{u} ∧ VectorLimitStatement.{u,t} ∧ RatioLimitStatement.{u,v,w,t}

end Langlands.Endoscopy.Weighted.Unramified.RankOne
