import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.JacquetLanglands.LocalCharacter
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.Group.GL.LocalFieldTopology
import Mathlib.RepresentationTheory.Irreducible

/-!
# The elliptic character of a discrete series representation near the identity

For an irreducible essentially square-integrable representation `π` of `GL_n(F)`, over a
nonarchimedean local field `F` of characteristic zero, the character of `π` is a nonzero
constant on the regular elliptic elements of some neighbourhood of `1`. This module states the
proposition and does not prove it. See the paired Markdown.
-/

namespace Langlands.JacquetLanglands

universe u uV

/-- **The elliptic character near the identity.** For every nonarchimedean local field `F` of
characteristic zero, every `n` and every irreducible essentially square-integrable
representation `π` of `GL_n(F)` on `V : Type uV`, there are a nonzero complex number `c` and a
neighbourhood `U` of `1` in `GL_n(F)` such that the character of `π` has the value `c` at every
regular elliptic element of `U`. -/
def EllipticCharacterNearOneStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ),
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π),
      π.IsIrreducible → IsEssentiallySquareIntegrable π →
      ∃ c : ℂ, c ≠ 0 ∧ ∃ U ∈ nhds (1 : GeneralLinear n F), ∀ γ ∈ U, IsRegularElliptic γ →
        HasCharacterValue π hπ γ c

end Langlands.JacquetLanglands
