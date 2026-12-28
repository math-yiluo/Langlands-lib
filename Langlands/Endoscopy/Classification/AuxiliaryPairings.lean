import Langlands.Endoscopy.Classification.LateGlobalization
import Langlands.Endoscopy.Classification.GeneralStep
import Langlands.Endoscopy.Classification.SquareSelection

/-! # Auxiliary component pairings on equal restricted characters -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open scoped Classical

universe u v w i g r o e

namespace PacketTable.Globalization
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,e} x)

abbrev Tuples := ∀ v, (Γ.aux v).packet.Occ
abbrev pointGroup (v : Γ.V) := (Γ.aux v).table.group (Γ.aux v).key
abbrev Tests := ∀ v, (Γ.pointGroup v).IdentityTest

/-- Equivalence on occurrences for the product of the supported test spaces. -/
def Agree (π ρ : Γ.Tuples) : Prop := ∀ v,
  (Γ.pointGroup v).SameRestriction ((Γ.aux v).packet.label (π v)) ((Γ.aux v).packet.label (ρ v))

/-- Auxiliary hypotheses on the unshifted packet labels. -/
structure Rows : Prop where
  free : ∀ v, (Γ.aux v).packet.MultiplicityFree
  action : ∀ v, (Γ.aux v).table.EvenAction (Γ.aux v).key

end PacketTable.Globalization

/-- Agreement of traces on the identity subgroup forces equal component
pairings there. The global product uses the localization of the actual blocks. -/
def AuxiliaryPairingsStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K},
    (B.packet x).MultiplicityFree → B.EvenAction x → ∀ j l,
    (B.group x).SameRestriction ((B.packet x).label j) ((B.packet x).label l) →
    ∀ y : Late.familyComponents (B.P x).family x.G.kind,
      (B.packet x).pairing j y = (B.packet x).pairing l y) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,e} x),
    Γ.Rows → ∀ π ρ, Γ.Agree π ρ → Γ.auxiliaryPairing π = Γ.auxiliaryPairing ρ

end Langlands.Endoscopy.Classification
