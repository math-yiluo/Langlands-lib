import Langlands.Global.Arithmetic.CMHalfWeightLocalNormControl

/-! # Idelic characters with a prescribed restriction to the base field -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Langlands.Global Global.AdelicFunctoriality Global.CMHalfWeight Global.CMUnramifiedInfinity

universe u v

/-- Realize compatible local characters and the prescribed restriction to the base
ideles, with no additional ramification. This is a character of the idele group. -/
def LateCMSeedStatement : Prop :=
  ∀ (K : Type u) (E : Type v) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (η : HeckeCharacter K) (S : Finset (FinitePlace K))
    (w : ∀ p : S, FinitePlacesAbove E p.val)
    (ρ : ∀ p : S, (FiniteCompletion E (w p).val)ˣ →ₜ* ℂˣ)
    (γ : (InfiniteAdeles E)ˣ →ₜ* ℂˣ),
    (∀ p ∉ S, η.IsUnramifiedAt p) →
    (∀ (p : S) (x : (FiniteCompletion K p.val)ˣ),
      ρ p (completionUnitInclusion p.val (w p).val x) = η.finiteComponent p.val x) →
    (∀ b : Ideles K, γ (infinityProjection (ideleInclusion (L := E) b)) =
      η.atInfinity (infinityProjection b)) →
    ∃ ψ : Ideles E →ₜ* ℂˣ,
      (∀ b : Ideles K, ψ (ideleInclusion (L := E) b) = η (ideleClassMap K b)) ∧
      (∀ (p : S) (x : (FiniteCompletion E (w p).val)ˣ),
        ψ (finiteIdeleInclusion E (w p).val x) = ρ p x) ∧
      (∀ q : FinitePlace E, (∀ p : S, q ≠ (w p).val) →
        ∀ x ∈ (Submonoid.ofClass (q.adicCompletionIntegers E)).units,
          ψ (finiteIdeleInclusion E q x) = 1) ∧
      ∀ z : (InfiniteAdeles E)ˣ, ψ (infiniteIdelesInclusion E z) = γ z

end Langlands.Endoscopy.Classification
