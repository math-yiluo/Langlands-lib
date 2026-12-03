import Langlands.Correspondence.Laumon.Completion
import Langlands.Correspondence.Laumon.FieldMonodromy
import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.Correspondence.Laumon.Slopes

/-!
# Slopes killed by Laumon's local Fourier transforms

Laumon (2.5.4), printed p. 167, gives vanishing at a finite target for slopes at least one
and at infinity for slopes at most one. The intervals include slope one. Both results
apply after exchanging the two Fourier lines.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The slopes of the lisse input, using its monodromy restricted to the absolute Galois group
of the completed end via `completionRestriction`. -/
abbrev localFourierInputSlopes {e : FourierEnd} (V : ProEtale.LisseSheaf ℓ (puncturedEnd k e)) :
    Set ℝ :=
  slopeSupport (MonoidHom.id _)
    ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V).restrict
      (completionRestriction k))

/-- Laumon (2.5.4), p. 167. The phases `(∞,0')` and `(∞',0)` kill lisse inputs whose
slopes are all at least one. -/
def LocalFourierInfinityZeroVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    (∀ V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity),
      localFourierInputSlopes (e := .infinity) V ⊆ Set.Ici 1 →
        IsZero (localFourierInfinityZero ℓ ψ V)) ∧
    (∀ V : ProEtale.LisseSheaf ℓ (puncturedEnd k .dualInfinity),
      localFourierInputSlopes (e := .dualInfinity) V ⊆ Set.Ici 1 →
        IsZero (localFourierInfinityZero ℓ ψ V))

/-- Laumon (2.5.4), p. 167. The phases `(∞,∞')` and `(∞',∞)` kill lisse inputs whose
slopes are all at most one. -/
def LocalFourierInfinityInfinityVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    (∀ V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity),
      localFourierInputSlopes (e := .infinity) V ⊆ Set.Iic 1 →
        IsZero (localFourierInfinityInfinity ℓ ψ V)) ∧
    (∀ V : ProEtale.LisseSheaf ℓ (puncturedEnd k .dualInfinity),
      localFourierInputSlopes (e := .dualInfinity) V ⊆ Set.Iic 1 →
        IsZero (localFourierInfinityInfinity ℓ ψ V))

end Langlands.Henniart.Laumon
