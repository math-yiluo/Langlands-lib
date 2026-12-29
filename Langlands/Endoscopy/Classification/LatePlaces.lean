import Langlands.Global.AdelicFunctoriality.LocalDegree

/-! # Large finite places for the auxiliary parameters -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped FiniteExtension

universe i

/-- Auxiliary places in degree one or two. `other` is the second index
in the isolation criterion with a fixed first index. -/
structure Late.Places (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (u : FinitePlace K) (S : Finset (FinitePlace K)) (B : ℕ)
    (I : Type i) [Fintype I] where
  V : Finset (FinitePlace K)
  nonempty : V.Nonempty
  away : u ∉ V
  avoid : Disjoint V S
  large : ∀ v ∈ V, ∀ n : ℕ, 0 < n → n ≤ B + 2 → (n : 𝓞 K) ∉ v.asIdeal
  odd : ∀ v ∈ V, (2 : 𝓞 K) ∉ v.asIdeal
  w : V → FinitePlace E
  injective : Function.Injective w
  above : ∀ v : V, (w v).asIdeal.LiesOver v.val.asIdeal
  unique : ∀ v : V, ∀ p : FinitePlace E, p.asIdeal.LiesOver v.val.asIdeal → p = w v
  unramified : ∀ v, Algebra.IsUnramifiedAt (𝓞 K) (w v).asIdeal
  degree : ∀ v : V, letI := above v
                    Module.finrank (FiniteCompletion K v.val) (FiniteCompletion E (w v)) =
                      Module.finrank K E
  other : V → I
  often : ∀ j : I, ∃ T : Finset V, T.card = 2 ^ Fintype.card I ∧ ∀ v ∈ T, other v = j

/-- A common supply of places for ordinary and unitary groups. -/
def LatePlacesStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E],
    Module.finrank K E ≤ 2 → ∀ (u : FinitePlace K) (S : Finset (FinitePlace K)) (B : ℕ)
      (I : Type i) [Fintype I] [Nonempty I], Nonempty (Late.Places K E u S B I)

end Langlands.Endoscopy.Classification
