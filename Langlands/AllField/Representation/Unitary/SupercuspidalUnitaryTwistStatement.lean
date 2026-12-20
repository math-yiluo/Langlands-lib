import Langlands.AllField.Group.GL.NormalizedCharacter
import Langlands.Representation.Classification.Supercuspidal
import Langlands.Representation.Unitary.Basic

/-!
# Supercuspidal representations of `GL_n` as real twists of unitarizable ones

Every irreducible supercuspidal smooth representation `ρ` of `GL_n(F)`, `n > 0`, over a
nonarchimedean local field `F` is isomorphic to `ρ₀ ⊗ |det|_F^s` for an irreducible
supercuspidal unitarizable `ρ₀` and a real number `s`. See the paired Markdown.
-/

namespace Langlands.AllField

open scoped NNReal

universe u r

/-- Every irreducible supercuspidal smooth representation `ρ` of `GL_n(F)`, `n > 0`, is
isomorphic to `ρ₀ ⊗ |det|_F^s` with `ρ₀` irreducible, supercuspidal and unitarizable and
`s` real. -/
def SupercuspidalUnitaryTwistStatement : Prop :=
  ∀ (F : Type u) [Field F] (T : LocalFieldData F),
    letI := T.topology
    ∀ (n : ℕ), 0 < n → ∀ ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear n F),
      ρ.IsIrreducible → GeneralLinear.IsSupercuspidal ρ.representation →
      ∃ (ρ₀ : SmoothRep.{0,u,r} ℂ (GeneralLinear n F)) (s : ℝ),
        ρ₀.IsIrreducible ∧ GeneralLinear.IsSupercuspidal ρ₀.representation ∧
        IsUnitarizable ρ₀.representation ∧
        ∃ e : ρ₀ ≃ₗ[ℂ] ρ, ∀ (g : GeneralLinear n F) (v : ρ₀),
          ρ.representation g (e v) =
            ((((T.determinantNorm n g : ℝ≥0) : ℝ) ^ s : ℝ) : ℂ) • e (ρ₀.representation g v)

end Langlands.AllField
