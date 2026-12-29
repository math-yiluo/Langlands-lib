import Langlands.Endoscopy.Classification.ConnectedRestriction
import Langlands.Endoscopy.Classification.IdentityUnitary
import Langlands.Endoscopy.Tempered.CosetRestrictionStatement

/-! # Local characters on the averaged identity component -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.HarmonicAnalysis
namespace Langlands.Endoscopy.Classification
universe g r b

namespace LocalGroup
variable (L : LocalGroup.{g})

/-- The open identity subgroup with the measure inherited from the full group. -/
abbrev onIdentity : LocalGroup.{g} where
  X := L.identity.toSubgroup
  lc := L.identity.isOpen.locallyCompactSpace
  haar := L.haar.comap Subtype.val
  isHaar := BaseChange.isHaarMeasure_comap_subtypeVal _ L.identity.isOpen L.haar
  identity := ⊤

/-- Restrict an identity-supported test to the open subgroup. -/
def inside (f : L.IdentityTest) : SchwartzBruhat L.onIdentity.X :=
  BaseChange.restrictTestFunction L.identity.toSubgroup L.identity.isOpen f.val

/-- The connected case or a choice of reflection in the index-two case. -/
inductive ComponentChoice
  | connected (index : L.identity.toSubgroup.index = 1)
  | reflected (index : L.identity.toSubgroup.index = 2) (D : L.Reflection)

variable {L}

def ComponentChoice.average (S : L.ComponentChoice) (f : L.IdentityTest) : L.IdentityTest :=
  match S with
  | .connected _ => f
  | .reflected _ D =>
    let F := Tempered.outerAverage D.c (L.inside f)
    ⟨SchwartzBruhat.extendZero L.identity.isOpen F,
      fun _ hx => SchwartzBruhat.extendZero_apply_of_not_mem L.identity.isOpen F hx⟩

end LocalGroup

/-- A full character is unchanged by the component average. On that average
the trace of a connected constituent is the full trace or half of it. -/
def LateComponentTraceStatement : Prop :=
  ∀ (L : LocalGroup.{g}) [L.haar.Regular] (S : L.ComponentChoice) (π : L.Irr.{g,r}),
    (∀ f, L.theta π (S.average f).val = L.theta π f.val) ∧
    ∀ (a : L.onIdentity.Irr.{g,b})
      (j : (L.onIdentity.model a).representation.IntertwiningMap
        ((L.model π).representation.comp L.identity.toSubgroup.subtype)),
      Function.Injective j →
      ∃ c : ℝ, (c = 1 ∨ c = 1 / 2) ∧
        ∀ f, L.onIdentity.theta a (L.inside (S.average f)) = (c : ℂ) * L.theta π f.val

end Langlands.Endoscopy.Classification
