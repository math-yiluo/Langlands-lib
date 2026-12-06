import Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist
import Mathlib.Data.ZMod.Basic

/-! # Twisting data for the central double twist from pairings and forms

Two constructors of `DoubleTwistDatum R M E`:

* `DoubleTwistDatum.ofMultiplicative`: from a family `σ_m` of normalized 2-cocycles on `E`
  that is multiplicative in the weight `m` and a family `τ_e` of symmetric normalized
  2-cocycles on `M` that is multiplicative in `e`; then the compatibility holds factorwise.
* `DoubleTwistDatum.ofForms`: from a bimultiplicative pairing `h : E × E → Rˣ` with
  `h ^ n = 1`, an additive map `q : M → ZMod n`, a homomorphism `ε : E → Rˣ` with `ε ^ 2 = 1`
  and a biadditive map `c : M × M → ZMod 2` with `ε(e) ^ c(a, b) = ε(e) ^ c(b, a)`, through
  `σ_m(e₁, e₂) = h(e₁, e₂) ^ q(m)` and `τ_e(a, b) = ε(e) ^ c(a, b)`.
-/

noncomputable section

universe u v x

namespace Langlands.RingTheory.GroupAlgebraComodule

variable {R : Type u} [CommRing R] {M : Type v} [AddMonoid M] {E : Type x} [Group E]

/-- Twisting data from a family `σ_m` of normalized 2-cocycles on `E` with
`σ_{a+b} = σ_a σ_b` and a family `τ_e` of symmetric normalized 2-cocycles on `M` with
`τ_{e₁e₂} = τ_{e₁} τ_{e₂}`. -/
def DoubleTwistDatum.ofMultiplicative (σ : M → E → E → Rˣ) (τ : E → M → M → Rˣ)
    (σ_one_left : ∀ m e, σ m 1 e = 1) (σ_one_right : ∀ m e, σ m e 1 = 1)
    (σ_cocycle : ∀ m e₁ e₂ e₃, σ m e₁ e₂ * σ m (e₁ * e₂) e₃ = σ m e₂ e₃ * σ m e₁ (e₂ * e₃))
    (isSymmetricCocycle_τ : ∀ e, IsSymmetricCocycle fun a b => (τ e a b : R))
    (σ_add : ∀ a b e₁ e₂, σ (a + b) e₁ e₂ = σ a e₁ e₂ * σ b e₁ e₂)
    (τ_mul : ∀ e₁ e₂ a b, τ (e₁ * e₂) a b = τ e₁ a b * τ e₂ a b) :
    DoubleTwistDatum R M E where
  σ := σ
  τ := τ
  σ_one_left := σ_one_left
  σ_one_right := σ_one_right
  σ_cocycle := σ_cocycle
  isSymmetricCocycle_τ := isSymmetricCocycle_τ
  τ_one a b := by
    have h := τ_mul 1 1 a b
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  compat a b e₁ e₂ := by
    rw [σ_add, τ_mul]
    ac_rfl

@[simp]
theorem DoubleTwistDatum.ofMultiplicative_σ (σ : M → E → E → Rˣ) (τ : E → M → M → Rˣ)
    (h₁ h₂ h₃ h₄ h₅ h₆) :
    (DoubleTwistDatum.ofMultiplicative σ τ h₁ h₂ h₃ h₄ h₅ h₆).σ = σ :=
  rfl

@[simp]
theorem DoubleTwistDatum.ofMultiplicative_τ (σ : M → E → E → Rˣ) (τ : E → M → M → Rˣ)
    (h₁ h₂ h₃ h₄ h₅ h₆) :
    (DoubleTwistDatum.ofMultiplicative σ τ h₁ h₂ h₃ h₄ h₅ h₆).τ = τ :=
  rfl

section Powers

/-- For `n ≠ 0` and an element `u` with `u ^ n = 1`, the power `u ^ k.val` is additive in `k : ZMod n`. -/
theorem pow_val_add_of_pow_eq_one {G : Type*} [Monoid G] {n : ℕ} [NeZero n] {u : G}
    (hu : u ^ n = 1) (k l : ZMod n) : u ^ (k + l).val = u ^ k.val * u ^ l.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hu, pow_add]

variable {n : ℕ} [NeZero n]

/-- Twisting data from a bimultiplicative pairing `h` on `E` with `h ^ n = 1`, an additive map
`q : M → ZMod n`, a homomorphism `ε : E → Rˣ` with `ε ^ 2 = 1` and a biadditive map
`c : M × M → ZMod 2` with `ε(e) ^ c(a, b) = ε(e) ^ c(b, a)`:
`σ_m(e₁, e₂) = h(e₁, e₂) ^ q(m)` and `τ_e(a, b) = ε(e) ^ c(a, b)`. -/
def DoubleTwistDatum.ofForms (h : E → E → Rˣ)
    (h_mul_left : ∀ e₁ e₂ e₃, h (e₁ * e₂) e₃ = h e₁ e₃ * h e₂ e₃)
    (h_mul_right : ∀ e₁ e₂ e₃, h e₁ (e₂ * e₃) = h e₁ e₂ * h e₁ e₃)
    (h_pow : ∀ e₁ e₂, h e₁ e₂ ^ n = 1) (q : M →+ ZMod n) (ε : E →* Rˣ)
    (ε_sq : ∀ e, ε e ^ 2 = 1) (c : M →+ M →+ ZMod 2)
    (hc : ∀ e a b, ε e ^ (c a b).val = ε e ^ (c b a).val) : DoubleTwistDatum R M E :=
  have h_one_left : ∀ e, h 1 e = 1 := fun e => by
    have h' := h_mul_left 1 1 e
    rw [one_mul] at h'
    exact mul_left_cancel (h'.symm.trans (mul_one _).symm)
  have h_one_right : ∀ e, h e 1 = 1 := fun e => by
    have h' := h_mul_right e 1 1
    rw [one_mul] at h'
    exact mul_left_cancel (h'.symm.trans (mul_one _).symm)
  DoubleTwistDatum.ofMultiplicative (fun m e₁ e₂ => h e₁ e₂ ^ (q m).val)
    (fun e a b => ε e ^ (c a b).val)
    (fun m e => by simp only [h_one_left, one_pow])
    (fun m e => by simp only [h_one_right, one_pow])
    (fun m e₁ e₂ e₃ => by
      simp only [h_mul_left, h_mul_right, mul_pow]
      simp only [mul_comm, mul_assoc])
    (fun e => {
      zero_left := fun b => by simp
      zero_right := fun a => by simp
      cocycle := fun a₁ a₂ a₃ => by
        simp only [map_add, AddMonoidHom.add_apply, pow_val_add_of_pow_eq_one (ε_sq e),
          Units.val_mul]
        ring
      symm := fun a b => by rw [hc] })
    (fun a b e₁ e₂ => by rw [map_add, pow_val_add_of_pow_eq_one (h_pow e₁ e₂)])
    (fun e₁ e₂ a b => by rw [map_mul, mul_pow])

@[simp]
theorem DoubleTwistDatum.ofForms_σ (h : E → E → Rˣ) (h₁ h₂ h₃) (q : M →+ ZMod n)
    (ε : E →* Rˣ) (h₄) (c : M →+ M →+ ZMod 2) (h₅) (m : M) (e₁ e₂ : E) :
    (DoubleTwistDatum.ofForms h h₁ h₂ h₃ q ε h₄ c h₅).σ m e₁ e₂ = h e₁ e₂ ^ (q m).val :=
  rfl

@[simp]
theorem DoubleTwistDatum.ofForms_τ (h : E → E → Rˣ) (h₁ h₂ h₃) (q : M →+ ZMod n)
    (ε : E →* Rˣ) (h₄) (c : M →+ M →+ ZMod 2) (h₅) (e : E) (a b : M) :
    (DoubleTwistDatum.ofForms h h₁ h₂ h₃ q ε h₄ c h₅).τ e a b = ε e ^ (c a b).val :=
  rfl

end Powers

end Langlands.RingTheory.GroupAlgebraComodule
