import Langlands.Endoscopy.Classification.LateCMExtension
import Langlands.Endoscopy.Classification.LateCMSeed
import Langlands.Global.HeckeCharacterFiniteOrder
import Langlands.Shimura.Unitary.CMData

/-! # CM Hecke character prescription at nonsplit places -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Langlands.Global Global.AdelicFunctoriality Global.CMHalfWeight Global.CMUnramifiedInfinity
open Langlands.Shimura
open NumberField (IsTotallyReal IsTotallyComplex)

universe u v

/-- Prescribe compatible finite components at nonsplit places, the restriction
to the totally real field and an infinite type up to independently variable powers.
No additional finite ramification is introduced. -/
def LateCMPrescriptionStatement : Prop :=
  ∀ (K : Type u) (E : Type v)
    [Field K] [NumberField K] [IsTotallyReal K] [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra K E] [Algebra.IsQuadraticExtension K E]
    (η : HeckeCharacter K) (S : Finset (FinitePlace K))
    (w : ∀ p : S, FinitePlacesAbove E p.val)
    (ρ : ∀ p : S, (FiniteCompletion E (w p).val)ˣ →ₜ* ℂˣ)
    (γ : (InfiniteAdeles E)ˣ →ₜ* ℂˣ),
    η.IsTrivialOnNorm E → (∀ p ∉ S, η.IsUnramifiedAt p) →
    (∀ (p : S) (q : FinitePlacesAbove E p.val), q = w p) →
    (∀ (p : S) (x : (FiniteCompletion K p.val)ˣ),
      ρ p (completionUnitInclusion p.val (w p).val x) = η.finiteComponent p.val x) →
    (∀ b : Ideles K, γ (infinityProjection (ideleInclusion (L := E) b)) =
      η.atInfinity (infinityProjection b)) →
    ∀ τ : InfinitePlace E, ∃ b : ℕ, ∀ r : InfinitePlace E → ℤ,
    ∃ χ : HeckeCharacter E,
      HeckeCharacter.comap (cmConjugation K E).toRingEquiv χ = χ⁻¹ ∧
      (∀ y : IdeleClasses K, χ (ideleClassInclusion (L := E) y) = η y) ∧
      (∀ (p : S) (x : (FiniteCompletion E (w p).val)ˣ), χ.finiteComponent (w p).val x = ρ p x) ∧
      (∀ q : FinitePlace E, (∀ p : S, q ≠ (w p).val) → χ.IsUnramifiedAt q) ∧
      ∀ z : (InfiniteAdeles E)ˣ, χ.atInfinity z = γ z * Late.angle τ z ^ b *
        ∏ t : InfinitePlace E, (Late.angle t z ^ NumberField.Units.torsionOrder E) ^ r t

end Langlands.Endoscopy.Classification
