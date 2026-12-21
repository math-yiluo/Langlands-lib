import Langlands.Endoscopy.Classification.LocalPackets

/-! # Temperedness of local packet labels with the torus criterion for O₂ -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Parameter Parameter.LocalKind

universe u v w i g r o

namespace LocalGroup
variable (L : LocalGroup.{g})

/-- The torus case of a group with two algebraic components, including split O₂. -/
def AbelianIndexTwo : Prop :=
  L.identity.toSubgroup.index = 2 ∧ ∀ a b : L.identity, a * b = b * a

open scoped Classical in
/-- On a torus extended by a group of order two, temperedness amounts to
unitarizability. The center of the extension can be finite even for a split torus. -/
def ComponentTempered (c : L.Irr) : Prop :=
  if L.AbelianIndexTwo then L.Unitary c else L.Tempered c

theorem componentTempered_iff_unitary (h : L.AbelianIndexTwo) (c : L.Irr) :
    L.ComponentTempered c ↔ L.Unitary c := by
  simp only [ComponentTempered, ite_eq_left h]

theorem componentTempered_iff_modCenter (h : ¬ L.AbelianIndexTwo) (c : L.Irr) :
    L.ComponentTempered c ↔ L.Tempered c := by
  simp only [ComponentTempered, ite_eq_right h]

theorem componentTempered_iff_modCenter_of_index_one (h : L.identity.toSubgroup.index = 1)
    (c : L.Irr) : L.ComponentTempered c ↔ L.Tempered c :=
  L.componentTempered_iff_modCenter (fun ha => (by decide : (1 : ℕ) ≠ 2) (h.symm.trans ha.1)) c
end LocalGroup

variable {W : Type u} [Group W] [TopologicalSpace W]
variable {K : Option (Quadratic W)}

namespace PacketTable
variable (B : PacketTable.{u,v,w,i,g,r,o} K)

def ComponentTemperedMembers (x : Key K) : Prop :=
  ∀ j, (B.group x).ComponentTempered ((B.packet x).label j)

theorem componentTemperedMembers_iff_unitaryMembers (x : Key K) (h : (B.group x).AbelianIndexTwo) :
    B.ComponentTemperedMembers x ↔ B.UnitaryMembers x :=
  forall_congr' fun _ => (B.group x).componentTempered_iff_unitary h _

end PacketTable
end Langlands.Endoscopy.Classification
