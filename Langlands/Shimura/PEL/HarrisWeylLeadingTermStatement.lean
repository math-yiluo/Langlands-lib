import Langlands.Shimura.PEL.HarrisEllipticWeylDenominator
import Mathlib.Analysis.Complex.Basic

/-! # The extremal term of a Harris Weyl alternant -/

noncomputable section

open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u

variable {I : Type u} [Fintype I] {n : ℕ} (d : I) (hn : 0 < n)

local notation "j₋" => (⟨n - 1, by omega⟩ : Fin n)

/-- Scale the negative diagonal line at the distinguished place. -/
def harrisScaleLastDiagonal (x : I → Fin n → ℂ) (z : ℂ) : I → Fin n → ℂ :=
  fun τ j => if τ = d ∧ j = j₋ then z * x τ j else x τ j

/-- Setting the last coordinate to zero in the full denominator removes the
noncompact-root factors. For the normalized numerator, strict decrease of
the distinguished exponents leaves exactly the signature alternant. -/
def HarrisWeylLeadingTermStatement : Prop :=
  ∀ (x : I → Fin n → ℂ) (a : I → Fin n → ℤ) (F : ℂ → ℂ) (c : ℂ),
    (∀ τ j, x τ j ≠ 0) → (∀ j, j ≠ j₋ → a d j₋ < a d j) → Continuous F →
    (∀ z : ℂ, z ≠ 0 →
      harrisWeylDenominator (harrisScaleLastDiagonal d hn x z) * (z ^ (a d j₋) * F z) =
        c * harrisFullWeylAlternant (fun y => ∏ τ, ∏ j, y τ j ^ a τ j)
          (harrisScaleLastDiagonal d hn x z)) →
    harrisWeylDenominator x * F 0 =
      (∏ j : {i : Fin n // i.val < n - 1}, (1 - x d j₋ / x d j.val)) *
        (c * harrisSignatureWeylAlternant d hn (fun y => ∏ τ, ∏ j, y τ j ^ a τ j) x)

end Langlands.Shimura.KottwitzReal
