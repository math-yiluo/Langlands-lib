import Langlands.Endoscopy.Parameter.ConjugateDuality

/-!
# Comparisons for parity

Mok §2.2, (2.2.3)–(2.2.8) and the forward argument in Lemma 2.2.1.
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter

open Matrix

universe u

/-- Conjugate the image by `P`. -/
def changeBasis {Γ : Type u} [Group Γ] {N : ℕ} (ρ : Γ →* GL (Fin N) ℂ)
    (P : GL (Fin N) ℂ) : Γ →* GL (Fin N) ℂ :=
  (MulAut.conj P).toMonoidHom.comp ρ

/-- Tensor with a character, viewed as a scalar matrix representation. -/
def characterTwist {Γ : Type u} [Group Γ] {N : ℕ} (ρ : Γ →* GL (Fin N) ℂ)
    (χ : Γ →* ℂˣ) : Γ →* GL (Fin N) ℂ where
  toFun g := GeneralLinearGroup.scalar (Fin N) (χ g) * ρ g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul]
    rw [mul_assoc, ← mul_assoc _ (ρ g), GeneralLinearGroup.scalar_commute (χ h),
      mul_assoc (ρ g), mul_assoc]

/-- The unsigned duality condition is equivalent to existence of the pairing. -/
def ConjugateDualityPairingStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] (D : ConjugationData Γ) (N : ℕ) (ρ : Γ →* GL (Fin N) ℂ),
    IsConjugateSelfDual D ρ ↔ ∃ B, IsInvariantPairing D ρ B

/-- Equivalence of Mok (2.2.4)–(2.2.5) with the invertible matrix equations (2.2.6). -/
def ParityMatrixStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] (D : ConjugationData Γ) (N : ℕ) (ρ : Γ →* GL (Fin N) ℂ)
    (ε : ℂ), HasParity D ρ ε ↔ HasMatrixParity D ρ ε

/-- Independence of the choice of outside lift, both with and without a fixed parity. -/
def ParityChangeLiftStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] (D : ConjugationData Γ) (N : ℕ) (ρ : Γ →* GL (Fin N) ℂ)
    (a : Γ), (IsConjugateSelfDual (D.changeLift a) ρ ↔ IsConjugateSelfDual D ρ) ∧
      ∀ ε, HasParity (D.changeLift a) ρ ε ↔ HasParity D ρ ε

/-- The duality, sign and determinant conditions descend to equivalence classes. -/
def ParityChangeBasisStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] (D : ConjugationData Γ) (N : ℕ) (ρ : Γ →* GL (Fin N) ℂ)
    (P : GL (Fin N) ℂ),
    (IsConjugateSelfDual D (changeBasis ρ P) ↔ IsConjugateSelfDual D ρ) ∧
    (∀ ε, HasParity D (changeBasis ρ P) ε ↔ HasParity D ρ ε) ∧
    GeneralLinearGroup.det.comp (changeBasis ρ P) = GeneralLinearGroup.det.comp ρ

/-- Twisting by a conjugate-self-dual character multiplies parity by its value on `d`. -/
def ParityCharacterTwistStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] (D : ConjugationData Γ) (N : ℕ) (ρ : Γ →* GL (Fin N) ℂ)
    (χ : Γ →* ℂˣ), (∀ g, χ (D.c g) = (χ g)⁻¹) →
    ((χ D.d : ℂ) = 1 ∨ (χ D.d : ℂ) = -1) ∧
    (IsConjugateSelfDual D (characterTwist ρ χ) ↔ IsConjugateSelfDual D ρ) ∧
    (∀ ε, HasParity D (characterTwist ρ χ) (ε * (χ D.d : ℂ)) ↔ HasParity D ρ ε) ∧
    GeneralLinearGroup.det.comp (characterTwist ρ χ) = χ ^ N * GeneralLinearGroup.det.comp ρ

end Langlands.Endoscopy.Parameter
