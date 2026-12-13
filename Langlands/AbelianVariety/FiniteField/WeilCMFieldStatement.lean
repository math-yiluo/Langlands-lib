import Langlands.AbelianVariety.FiniteField.HondaTateStatement
import Mathlib.NumberTheory.NumberField.CMField

/-! # A CM field for an integral Weil number -/

open NumberField IsDedekindDomain

namespace Langlands.AbelianVariety

/-- A CM field containing the Weil number in which every residue degree above
`p` is a multiple of the exponent in the size of the ground field. -/
def WeilCMFieldStatement : Prop :=
  ∀ (p a : ℕ) [Fact p.Prime], 0 < a → ∀ α : ℂ, IsWeilQNumber (p ^ a) α →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsCMField L)
      (σ : L →+* ℂ) (x : L), σ x = α ∧
      ∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal → a ∣ w.asIdeal.inertiaDeg ℤ

end Langlands.AbelianVariety
