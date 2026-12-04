import Langlands.BaseChange.CharacterFunction
import Langlands.BaseChange.KappaLift
import Langlands.Group.GL.LocalFieldTopology
import Mathlib.RepresentationTheory.Irreducible

/-!
# Statement: local integrability of `κ`-twisted characters of `GL_n(F)`

Henniart–Lemaire, *Formules de caractères pour l'induction automorphe* (2010), 2.7 (printed
pp. 50–51), for a nonarchimedean local field `F` of characteristic zero. Let `κ` be a character
of `F^×`, `π` an irreducible admissible representation of `GL_n(F)` and `A` a nonzero
intertwining operator from `(κ ∘ det) ⊗ π` to `π` (`IsKappaIntertwiner κ π A`). The twisted
distribution `φ ↦ tr(π(φ) ∘ A)` is integration against a function, locally integrable for every
Haar measure, that is locally constant near every regular semisimple element. This module states
this and does not prove it. See the paired Markdown.
-/

namespace Langlands.BaseChange

open Langlands.JacquetLanglands

/-- For a nonarchimedean local field `F` of characteristic zero, `n : ℕ` and a character `κ` of
`F^×`: for every irreducible admissible representation `π` of `GL_n(F)` on a complex vector space
`V : Type uV` and every nonzero intertwiner `A` from `(κ ∘ det) ⊗ π` to `π`, the twisted
character `φ ↦ tr(π(φ) ∘ A)` is represented by a function `Θ : GL_n(F) → ℂ`, locally integrable
for every Haar measure, that is locally constant near every regular semisimple element
(Henniart–Lemaire 2010, 2.7, printed pp. 50–51). -/
def KappaTwistedCharacterLocalIntegrabilityStatement.{u, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) (κ : Fˣ →* Circle),
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π), π.IsIrreducible →
      ∀ A : Module.End ℂ V, IsKappaIntertwiner κ π A →
      ∃ Θ : GeneralLinear n F → ℂ, IsTwistedCharacterFunction π hπ A Θ ∧
        ∀ g : GeneralLinear n F, IsRegularSemisimple g → ∀ᶠ x in nhds g, Θ x = Θ g

end Langlands.BaseChange
