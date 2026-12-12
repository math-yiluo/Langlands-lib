import Langlands.BaseChange.Unitary.TotallyRealCyclicEtaleGlobalizationStatement
import Langlands.Global.Arithmetic.CharacterPrescriptionStatement

/-! # Exact-exponent Grunwald–Wang over totally real fields -/

namespace Langlands.Global

open Langlands.BaseChange.Unitary

/-- Prescribe finite-order local characters with exponent dividing `n`, and the
trivial archimedean character, under the free-place condition. -/
def TotallyRealGrunwaldWangStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (S : Finset (FinitePlace K)) (n : ℕ), 0 < n → HasFreeGrunwaldWangPlace K S n →
    ∀ η : (v : S) → (FiniteCompletion K v.val)ˣ →ₜ* ℂˣ,
      (∀ v, η v ^ n = 1) →
      ∃ χ : HeckeCharacter K, χ ^ n = 1 ∧
        χ.HasPrescribedFiniteComponents S η ∧ χ.HasPrescribedInfinityComponent 1

end Langlands.Global
