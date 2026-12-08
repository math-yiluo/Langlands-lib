import Langlands.Global.Factors.HeckeCompletedLFunction

/-! # Existence of the completed L-function of a Hecke character

Hecke proved that the L-function of a Hecke character has a meromorphic continuation to the
whole plane (Tate's thesis gives the adelic proof). `HeckeCompletedLFunctionExistenceStatement`
asserts that every Hecke character `χ` of a number field has a completed L-function in the sense
of `HeckeCharacter.IsCompletedLFunction`. The statement is not proved here.
-/

namespace Langlands.Global

universe u

/-- Every Hecke character `χ` of a number field `K` has a completed L-function: a function `Λ`
meromorphic on `ℂ` such that, for `Re s` large, the product over the finite places of the local
factors of `χ` at `s` converges to `Λ s` times the denominators of the archimedean local factors
(`HeckeCharacter.IsCompletedLFunction`). -/
def HeckeCompletedLFunctionExistenceStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (χ : HeckeCharacter K),
    ∃ Λ : ℂ → ℂ, χ.IsCompletedLFunction Λ

end Langlands.Global
