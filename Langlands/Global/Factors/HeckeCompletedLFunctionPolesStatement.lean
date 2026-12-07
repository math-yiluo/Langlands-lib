import Langlands.Global.Factors.HeckeCompletedLFunction
import Langlands.Global.IdeleAbsoluteValue

/-!
# The poles of a completed Hecke L-function

Let `χ` be a Hecke character of a number field `K` and `Λ` its completed L-function
`s ↦ L(χ‖·‖^s)` (`HeckeCharacter.IsCompletedLFunction`). Hecke's theorem, in the form of Tate's
thesis, says that `Λ` is holomorphic at `s₀` unless `χ‖·‖^{s₀}` is the trivial character or the
idele norm `‖·‖`, and that at these two kinds of points `Λ` has a simple pole.
`HeckeCompletedLFunctionPolesStatement` states this. The statement is not proved here. See the
paired Markdown.
-/

noncomputable section

universe u

namespace Langlands.Global

open Filter
open scoped NNReal Topology

/-- The poles of completed Hecke L-functions (Hecke; Tate's thesis, Main Theorem 4.4.1). Let `χ`
be a Hecke character of a number field `K` and `Λ` with `χ.IsCompletedLFunction Λ`, and let
`s₀ ∈ ℂ`.

* If `χ‖·‖^{s₀}` is the trivial character or the idele norm, `(s - s₀) Λ s` agrees near `s₀`, at
  the points where `Λ` is analytic, with a function analytic at `s₀` that does not vanish at `s₀`:
  `Λ` has a simple pole at `s₀`.
* Otherwise `Λ` agrees near `s₀`, at the points where it is analytic, with a function analytic at
  `s₀`: `Λ` is holomorphic at `s₀`.

The characters are compared on the ideles: `χ‖·‖^{s₀}` is trivial when
`χ(x) ‖x‖^{s₀} = 1` for every idele `x`, and it is the idele norm when `χ(x) ‖x‖^{s₀} = ‖x‖` for
every idele `x`. -/
def HeckeCompletedLFunctionPolesStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (χ : HeckeCharacter K) (Λ : ℂ → ℂ),
    χ.IsCompletedLFunction Λ → ∀ s₀ : ℂ,
      (((∀ x : Ideles K, (χ.onIdeles x : ℂ) *
            (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s₀ = 1) ∨
          (∀ x : Ideles K, (χ.onIdeles x : ℂ) *
            (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s₀ =
              (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ))) →
        ∃ c : ℂ → ℂ, AnalyticAt ℂ c s₀ ∧ c s₀ ≠ 0 ∧
          ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ Λ s → (s - s₀) * Λ s = c s) ∧
      ((¬ ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
            (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s₀ = 1) →
        (¬ ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
            (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s₀ =
              (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) →
        ∃ c : ℂ → ℂ, AnalyticAt ℂ c s₀ ∧ ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ Λ s → Λ s = c s)

end Langlands.Global
