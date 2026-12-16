import Langlands.CategoryTheory.GroupoidCardinality

/-!
# Twisted points of a quotient

The conventions are those of Ngô, §8.1, with geometric Frobenius acting by `σ` and `τ`.
-/

open CategoryTheory Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v t w

/-- A point together with an isomorphism from its Frobenius translate. -/
@[ext] structure TwistedPoint {P : Type u} [Group P] {M : Type v} [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (_he : ∀ h m, τ (h • m) = σ h • τ m) where
  point : M
  twist : P
  fixed : twist • τ point = point

variable {P : Type u} [Group P] {M : Type v} [MulAction P M]
  {σ : P ≃* P} {τ : M ≃ M} {he : ∀ h m, τ (h • m) = σ h • τ m}

/-- Change of trivialization acts by Frobenius-twisted conjugation. -/
instance : MulAction P (TwistedPoint σ τ he) where
  smul h x := ⟨h • x.point, h * x.twist * (σ h)⁻¹, by
    rw [he, mul_smul, inv_smul_smul, mul_smul, x.fixed]⟩
  one_smul x := by
    apply TwistedPoint.ext
    · exact one_smul P x.point
    · change 1 * x.twist * (σ 1)⁻¹ = x.twist
      simp
  mul_smul g h x := by
    apply TwistedPoint.ext
    · exact mul_smul g h x.point
    · change g * h * x.twist * (σ (g * h))⁻¹ = g * (h * x.twist * (σ h)⁻¹) * (σ g)⁻¹
      simp only [map_mul, mul_inv_rev, mul_assoc]

/-- Objects are twisted points. An arrow labelled `h` carries `(m,p)` to
`(h • m, h * p * (σ h)⁻¹)`. -/
abbrev TwistedGroupoid (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m) :=
  ActionCategory P (TwistedPoint σ τ he)

/-- Evaluation on the twist descends along arrows for an invariant character. -/
def twistWeight (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m)
    {K : Type w} [Field K] (χ : P →* Kˣ) (hχ : ∀ h, χ (σ h) = χ h) :
    Weight (TwistedGroupoid σ τ he) K where
  val x := χ x.back.twist
  invariant {x y} f := by
    have hf : (f.hom : P) • x.back = y.back := f.map_val
    have ht : f.hom * x.back.twist * (σ f.hom)⁻¹ = y.back.twist :=
      congrArg TwistedPoint.twist hf
    rw [← ht, map_mul, map_mul, map_inv, hχ, mul_comm (χ f.hom), mul_assoc, mul_inv_cancel,
      mul_one]

/-- Fixed points of a single twist, before passing to isomorphism classes. -/
abbrev FixedTwist (p : P) (τ : M ≃ M) := {m : M // p • τ m = m}

/-- Rational points of the kernel of the component map. -/
abbrev FixedKernel {B : Type t} [Group B] (c : P →* B) (σ : P ≃* P) :=
  {h : P // c h = 1 ∧ σ h = h}

/-- A finite component average using Lang surjectivity on the kernel. Frobenius
may permute the components, and the chosen section need only be a map of sets. -/
def ComponentAverageStatement : Prop :=
  ∀ (P : Type u) [CommGroup P] (M : Type v) [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m)
    (B : Type t) [CommGroup B] [Fintype B] (σB : B ≃* B)
    (c : P →* B) (hc : ∀ h, c (σ h) = σB (c h)) (s : B → P),
    Function.RightInverse s c →
    (∀ k, c k = 1 → ∃ h, c h = 1 ∧ h * (σ h)⁻¹ = k) →
    Finite (FixedKernel c σ) → (∀ b, Finite (FixedTwist (s b) τ)) →
    ∃ H : IsFinite (TwistedGroupoid σ τ he),
      ∀ (K : Type w) [Field K] [CharZero K] (κ : B →* Kˣ) (hκ : ∀ b, κ (σB b) = κ b),
        (Nat.card (FixedKernel c σ) : K) *
          weightedCard H (twistWeight σ τ he (κ.comp c) (fun h => by
            simp only [MonoidHom.comp_apply, hc, hκ])) =
        (∑ b, (κ b : K) * (Nat.card (FixedTwist (s b) τ) : K)) / (Nat.card B : K)

end Langlands.Ngo.Counting
