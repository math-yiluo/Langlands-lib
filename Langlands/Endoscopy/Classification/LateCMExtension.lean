import Langlands.Global.Arithmetic.CMHalfWeightFiniteControl
import Langlands.Global.HeckeCharacterTransport

/-! # CM extension at nonsplit places with variable archimedean weights -/

noncomputable section
set_option autoImplicit false
open scoped NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global Global.AdelicFunctoriality Global.CMHalfWeight
open NumberField (IsCMField)

universe u

/-- The archimedean quotient character in the chosen coordinate at a complex place. -/
def Late.angle {K : Type u} [Field K] [NumberField K] (v : InfinitePlace K)
    (z : (InfiniteAdeles K)ˣ) : ℂˣ :=
  InfinityType.coordinate v z / star (InfinityType.coordinate v z)

/-- Extend a character compatible with norms and real principal ideles. At a place fixed
by CM conjugation the entire local character is retained, and at any other finite place
its restriction to the integral units is retained. -/
def LateCMExtensionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsCMField K],
    let c := (IsCMField.complexConj K).toRingEquiv
    ∀ (ψ : Ideles K →ₜ* ℂˣ), (∀ x, ψ (x * ideleEquiv c x) = 1) →
    (∀ a : Kˣ, conjugationRatio a = 1 → ψ (diagonalUnits K a) = 1) →
    ∀ τ : InfinitePlace K, ∃ b : ℕ, ∀ r : InfinitePlace K → ℤ,
    ∃ χ : HeckeCharacter K, HeckeCharacter.comap c χ = χ⁻¹ ∧
      (∀ (w : FinitePlace K) (a : (FiniteCompletion K w)ˣ),
        finitePlaceEquiv c w = w ∨ a ∈ (Submonoid.ofClass (w.adicCompletionIntegers K)).units →
        χ.finiteComponent w a = ψ (finiteIdeleInclusion K w a)) ∧
      ∀ z : (InfiniteAdeles K)ˣ,
        χ.atInfinity z = ψ (infiniteIdelesInclusion K z) * Late.angle τ z ^ b *
          ∏ v : InfinitePlace K, (Late.angle v z ^ NumberField.Units.torsionOrder K) ^ r v

end Langlands.Endoscopy.Classification
