import Langlands.Stabilization.Local.Archimedean.SigmaStability

/-! # Coroot multiplier spaces and endoscopic inclusion (MW IX.5.4, IX.6.8) -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.Archimedean

universe v e t t'

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] {E : Type e}

/-- Nonzero restrictions of absolute coroots to the complex parameter space. -/
def corootRestrictions {T : Type t} (roots : Set T) (r : T → (V →L[ℂ] ℂ)) :
    Set (V →L[ℂ] ℂ) := {α | α ≠ 0 ∧ ∃ β ∈ roots, r β = α}

/-- Independent restricted coroots with purely imaginary shifts. -/
def corootMonomials (n : ℕ) (S : Set (V →L[ℂ] ℂ)) : Set (GammaMonomial V) :=
  {b | ∃ p : Fin n → (V →L[ℂ] ℂ) × ℂ, Finset.univ.image p = b ∧
    LinearIndependent ℂ (fun i => (p i).1) ∧ ∀ i, (p i).1 ∈ S ∧ (p i).2.re = 0}

/-- MW IX.5.4, evaluated along `axis`, with `n` the relative rank. -/
def corootMultipliers (axis : E → V) (n : ℕ) (S : Set (V →L[ℂ] ℂ)) : Submodule ℂ (E → ℂ) :=
  Submodule.span ℂ ((fun b => gammaOneProduct b ∘ axis) '' corootMonomials n S)

/-- The multiplier span respects inclusion up to signs. Apply this to the
coroot map of IX.6.8 and to a choice of positive directions in IX.5.15. -/
def CorootMultipliersStatement : Prop :=
  ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] {E : Type e}
    (axis : E → V) (n : ℕ),
    (∀ S R : Set (V →L[ℂ] ℂ), (∀ α ∈ S, α ∈ R ∨ -α ∈ R) →
      corootMultipliers axis n S ≤ corootMultipliers axis n R) ∧
    (∀ {T : Type t} {T' : Type t'} (roots : Set T) (roots' : Set T')
      (r : T → (V →L[ℂ] ℂ)) (r' : T' → (V →L[ℂ] ℂ)) (p : T → T'),
      roots' ⊆ p '' roots → (∀ β ∈ roots, r' (p β) = r β) →
      corootRestrictions roots' r' ⊆ corootRestrictions roots r ∧
      corootMultipliers axis n (corootRestrictions roots' r') ≤
        corootMultipliers axis n (corootRestrictions roots r)) ∧
    ∀ (S R : Set (V →L[ℂ] ℂ)) (d : V) (H : Set ((V →L[ℂ] ℂ) × ℂ))
      (U : Submodule ℂ (E → ℂ)),
      let args := {a : (V →L[ℂ] ℂ) × ℂ | a.1 ∈ R ∧ a.2.re = 0}
      0 < n → U ≤ corootMultipliers axis n S → (∀ α ∈ S, α ∈ R ∨ -α ∈ R) →
      (∀ α ∈ R, 0 < (α d).re) →
      (∀ b ∈ corootMonomials n R, ∀ A B : GammaMonomial V,
        ↑A ⊆ args → ↑B ⊆ H → GammaCoordinates A B b n) →
      ∃ P : GammaPresentation U V, P.axis = axis ∧ P.rank = n ∧ P.direction = d ∧
        P.args = args ∧ P.exceptional = H

end Langlands.Stabilization.Local.Archimedean
