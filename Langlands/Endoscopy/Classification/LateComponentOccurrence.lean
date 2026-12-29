import Langlands.Endoscopy.Classification.LateComparison
import Langlands.Representation.Unitary.FiniteIndexOccurrence

/-! # Full local terms over an occurrence on the identity subgroup -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
universe g r b

namespace LocalGroup
variable (L : LocalGroup.{g}) {V : Type r} [AddCommGroup V] [Module ℂ V]
    {P : Type b} [AddCommGroup P] [Module ℂ P]
    (σ : Representation ℂ L.identity.toSubgroup V)
    (ρ : Representation ℂ L.identity.toSubgroup P) (i : σ.IntertwiningMap ρ)

/-- A split occurrence of the connected factor in a full irreducible label,
with the induced embedding into the original ambient space coinduced to the
full group. -/
structure ComponentOccurrence where
  label : L.Irr.{g,r}
  project : Representation.IntertwiningMap
    ((L.model label).representation.comp L.identity.toSubgroup.subtype) σ
  inc : σ.IntertwiningMap ((L.model label).representation.comp L.identity.toSubgroup.subtype)
  split : ∀ v, project (inc v) = v
  inj : Function.Injective (Clifford.coindLift L.identity.toSubgroup
    (L.model label).representation (i.comp project))

variable {L σ ρ i}

def ComponentOccurrence.toDiscreteTerm [L.identity.toSubgroup.FiniteIndex]
    (A : L.ComponentOccurrence σ ρ i) (h : InvariantPositiveForm ρ) :
    L.DiscreteTerm.{g,r,max g b} where
  label := A.label
  space := Representation.coindV L.identity.toSubgroup.subtype ρ
  action := ρ.coind L.identity.toSubgroup.subtype
  form := finiteIndexCoinductionPositiveForm L.identity.toSubgroup h
  inclusion := Clifford.coindLift L.identity.toSubgroup (L.model A.label).representation
    (i.comp A.project)
  inj := A.inj

end LocalGroup

/-- The occurrence on the identity component gives a full term on the
coinduction of the same unitary action. -/
def LateComponentOccurrenceStatement : Prop :=
  ∀ (L : LocalGroup.{g}) [SecondCountableTopology L.X]
    [L.identity.toSubgroup.Normal] [L.identity.toSubgroup.FiniteIndex]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {P : Type b} [AddCommGroup P] [Module ℂ P]
    (σ : Representation ℂ L.identity.toSubgroup V), IsAdmissible σ → σ.IsIrreducible →
    ∀ (ρ : Representation ℂ L.identity.toSubgroup P) (_ : InvariantPositiveForm ρ)
      (i : σ.IntertwiningMap ρ), Function.Injective i → Nonempty (L.ComponentOccurrence σ ρ i)

end Langlands.Endoscopy.Classification
