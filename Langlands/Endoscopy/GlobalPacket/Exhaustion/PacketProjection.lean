import Langlands.Endoscopy.GlobalPacket.Restricted
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Complex

/-! # Projection of restricted packet characters onto the prescribed sign -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet

universe u v w r g d

/-- Occurrences unramified at almost all places, with `U` specifying the local
unramified occurrences. Triviality of a pairing alone does not define `U`. -/
abbrev RestrictedOccurrences {V : Type u} {B : V → Type v} [∀ v, AddCommGroup (B v)]
    {Irr : V → Type w} {P : ∀ v, PairedPacket.{w,v,r} (Irr v) (B v)}
    (U : ∀ v, Set (P v).Occ) :=
  {π : Restricted P // {v | π.occ v ∉ U v}.Finite}

/-- Finite component projection, including all multiplicity copies. -/
def projectedTrace {G : Type g} [AddCommGroup G] [Fintype G]
    (C : Type d) [Fintype C] (ε : AddChar G ℂ) (Z : G → ℂ) : ℂ :=
  (Fintype.card C : ℂ) * ((Fintype.card G : ℂ)⁻¹ * ∑ s, ε (-s) * Z s)

/-- Expand the local packet sums for a tensor with unit factors outside `S`,
then project the global character onto `ε`. -/
def PacketProjectionStatement : Prop :=
  ∀ {V : Type u} {B : V → Type v} [∀ v, AddCommGroup (B v)] {Irr : V → Type w}
    (P : ∀ v, PairedPacket.{w,v,r} (Irr v) (B v)) (U : ∀ v, Set (P v).Occ)
    {G : Type g} [AddCommGroup G] [Fintype G] (loc : ∀ v, G →+ B v)
    (ε : AddChar G ℂ) (C : Type d) [Fintype C] (S : Finset V)
    (L : ∀ v, (P v).Occ → ℂ) (T : RestrictedOccurrences (P := P) U → ℂ),
    (∀ v, v ∉ S → ∃! i, i ∈ U v) →
    (∀ v, v ∉ S → ∀ i ∈ U v, (P v).pairing i = 1) →
    (∀ π, (∀ v, v ∉ S → π.val.occ v ∈ U v) → T π = ∏ v ∈ S, L v (π.val.occ v)) →
    (∀ π, (∃ v, v ∉ S ∧ π.val.occ v ∉ U v) → T π = 0) →
    let Z := fun s : G => ∏ v ∈ S, ∑ i : (P v).Occ, (P v).pairing i (loc v s) * L v i
    (∀ s, HasSum (fun π => π.val.pairing loc s * T π) (Z s)) ∧
    HasSum (fun a : C × {π : RestrictedOccurrences (P := P) U // π.val.pairing loc = ε} =>
      T a.2.val) (projectedTrace C ε Z)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
