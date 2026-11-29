import Langlands.Group.GL.LocalFieldTopology
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.JacquetLanglands.LocalCharacter
import Langlands.JacquetLanglands.RegularElliptic
import Mathlib.RepresentationTheory.Irreducible

/-!
# The character of a square-integrable representation near the identity

`SquareIntegrableCharacterNearIdentityStatement` asserts that the character of an irreducible
representation of `GL_n(F)` that is square-integrable modulo the centre is a nonzero constant on
the regular elliptic elements of a neighbourhood of `1` (Henniart–Lemaire 2011, II.6.7, by the
Jacquet–Langlands correspondence). Statement only; not proved here. See the paired Markdown.
-/

noncomputable section

namespace Langlands.JacquetLanglands

universe u uV

/-- The character of a square-integrable representation is a nonzero constant on the regular
elliptic elements near `1` (Henniart–Lemaire 2011, II.6.7; Deligne–Kazhdan–Vignéras, via the
Jacquet–Langlands correspondence). Let `F` be a nonarchimedean local field of characteristic
zero and `0 < n`. For every irreducible admissible representation `π` of `GL_n(F)` on a complex
vector space `V` that is square-integrable modulo the centre, there are a complex number
`c ≠ 0` and a neighbourhood `U` of `1` such that the character of `π` has the value `c` at every
regular elliptic `γ ∈ U`. -/
def SquareIntegrableCharacterNearIdentityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ),
    0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear n F) V)
      (hπ : IsAdmissible π), π.IsIrreducible → IsSquareIntegrable π →
      ∃ c : ℂ, c ≠ 0 ∧ ∃ U ∈ nhds (1 : GeneralLinear n F), ∀ γ ∈ U, IsRegularElliptic γ →
        HasCharacterValue π hπ γ c

end Langlands.JacquetLanglands
