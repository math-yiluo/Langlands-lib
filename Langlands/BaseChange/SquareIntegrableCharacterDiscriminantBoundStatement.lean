import Langlands.BaseChange.WeylIntegrationData
import Langlands.Group.GL.LocalFieldTopology
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.JacquetLanglands.LocalCharacter
import Mathlib.RepresentationTheory.Irreducible

/-! # Discriminant bound for the character of a square-integrable representation -/

namespace Langlands.BaseChange

open Langlands.JacquetLanglands

/-- For an irreducible representation `ρ` of `GL_n(F)` that is square-integrable modulo the
center, `|D(g)|^{1/2} |Θ_ρ(g)|` is bounded on the regular semisimple set. Here `D` is the Weyl
discriminant and `|·|` the normalized absolute value of `F`. The bound applies to every
character value of `ρ` at a regular semisimple element. -/
def SquareIntegrableCharacterDiscriminantBoundStatement.{u, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ),
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsSquareIntegrable ρ),
      ρ.IsIrreducible →
      ∃ C : ℝ, ∀ (g : GeneralLinear n F) (c : ℂ), IsRegularSemisimple g →
        HasCharacterValue ρ hρ.isAdmissible g c →
          ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) ≤ C

end Langlands.BaseChange
