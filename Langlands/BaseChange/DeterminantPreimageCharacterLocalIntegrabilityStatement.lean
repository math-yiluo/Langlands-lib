import Langlands.BaseChange.CharacterFunction
import Langlands.JacquetLanglands.CharacterStatements
import Langlands.Group.GL.LocalFieldTopology
import Mathlib.RepresentationTheory.Irreducible

/-!
# Statement: local integrability of characters of `det⁻¹(N) ⊆ GL_n(F)`

For a nonarchimedean local field `F` of characteristic zero, an open subgroup `N` of finite index
in `F^×` and `n : ℕ`, let `G_N = det⁻¹(N)`, an open normal subgroup of finite index in
`GL_n(F)` containing `SL_n(F)`. The character of every irreducible admissible representation of
`G_N` is given by a function on `G_N`, locally integrable for every Haar measure, that is locally
constant near every element regular semisimple in `GL_n(F)`. For `n ≥ 1` this is
Harish-Chandra's theorem (Harish-Chandra 1999, Theorem 16.3, printed p. 75) transported to
`G_N`. For `n = 0` the group `G_N` is trivial and the character is the constant function whose
value is the dimension of the representation space. This module states this and does not prove
it. See the paired Markdown.
-/

namespace Langlands.BaseChange

open Langlands.JacquetLanglands

/-- For a nonarchimedean local field `F` of characteristic zero, `n : ℕ` and an open subgroup
`N` of finite index in `F^×`, let `G_N = det⁻¹(N)` (`N.comap GeneralLinear.determinant`), with
the subspace topology from `GL_n(F)`. The character of every irreducible admissible
representation `ρ` of `G_N` on a complex vector space `V : Type uV` is represented by a function
`Θ : G_N → ℂ`, locally integrable for every Haar measure on `G_N`, that is locally constant near
every element of `G_N` regular semisimple in `GL_n(F)` (for `n ≥ 1`, Harish-Chandra 1999,
Theorem 16.3, printed p. 75; for `n = 0`, `G_N` is trivial). -/
def DeterminantPreimageCharacterLocalIntegrabilityStatement.{u, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) (N : Subgroup Fˣ) (hN : IsOpen (N : Set Fˣ)), N.FiniteIndex →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    haveI : LocallyCompactSpace (N.comap (GeneralLinear.determinant (n := n) (R := F))) :=
      (hN.preimage (GeneralLinear.determinantContinuous (n := n) (R := F)).continuous
        ).locallyCompactSpace
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (N.comap (GeneralLinear.determinant (n := n) (R := F))) V)
      (hρ : IsAdmissible ρ), ρ.IsIrreducible →
      ∃ Θ : N.comap (GeneralLinear.determinant (n := n) (R := F)) → ℂ,
        IsCharacterFunction ρ hρ Θ ∧
        ∀ g : N.comap (GeneralLinear.determinant (n := n) (R := F)),
          IsRegularSemisimple (g : GeneralLinear n F) → ∀ᶠ x in nhds g, Θ x = Θ g

end Langlands.BaseChange
