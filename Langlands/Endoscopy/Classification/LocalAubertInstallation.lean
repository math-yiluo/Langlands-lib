import Langlands.Endoscopy.Classification.LocalAubert

/-! # Extending the tempered table by the Aubert packets -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.AubertFamily
open Packet
open scoped Classical
universe u v w i g r o l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)

/-- Keep all tempered entries. Use the constructed packet at every remaining
co-tempered key through the specified degree. -/
def extend : PacketTable.{u,v,w,i,g,r,o} K :=
  { B with packet := fun x =>
      if h : x.G.degree ≤ n ∧ x.G.CoTempered x.ψ ∧ ¬ x.G.Tempered x.ψ then
        (U.source x h.1 h.2.1).packet U.J
      else B.packet x }

theorem extend_tempered {x : Key K} (ht : x.G.Tempered x.ψ) :
    U.extend.packet x = B.packet x := by
  exact dite_eq_right fun h => h.2.2 ht

theorem extend_outside {x : Key K} (h : ¬ (x.G.degree ≤ n ∧ x.G.CoTempered x.ψ)) :
    U.extend.packet x = B.packet x := by
  exact dite_eq_right fun hx => h ⟨hx.1, hx.2.1⟩

theorem extend_new {x : Key K} (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    (ht : ¬ x.G.Tempered x.ψ) :
    U.extend.packet x = (U.source x h c).packet U.J :=
  dite_eq_left ⟨h, c, ht⟩

/-- Use the same duality, infinitesimal classes, component maps and weight
strings after adjoining the co-tempered packets. -/
def installed : U.extend.AubertFamily.{u,v,w,i,g,r,o,l} n where
  R := U.R
  J := ⟨U.J.dual, U.J.injective, U.J.sign, U.J.virtual⟩
  source x h c :=
    let X := U.source x h c
    ⟨⟨X.swap.φ, X.swap.tempered, X.swap.swapped, X.swap.quotient⟩, X.weights, X.good, X.bad⟩

variable (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)

/-- Changing the output entries has no effect on any input occurrence
or its pairing, since every source is tempered. -/
theorem old_eq :
    (U.installed.source x h c).swap.old = (U.source x h c).swap.old := by
  let d := (U.source x h c).swap
  let pull : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P d.original) →
      ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x) := fun Q =>
    { Occ := Q.Occ
      label := fun j => (show (B.P d.original).group = (B.P x).group from
        B.unique ((B.group_eq d.original).trans (B.group_eq x).symm)) ▸ Q.label j
      pairing := fun j => (Q.pairing j).compAddMonoidHom d.quotient.toAddMonoidHom }
  exact congrArg pull (U.extend_tempered (x := d.original) d.tempered)

theorem packet_eq :
    (U.installed.source x h c).packet U.installed.J = (U.source x h c).packet U.J := by
  let X := U.source x h c
  exact congrArg (fun Q => (B.P x).family.coTemperedPacket U.R.dual
    (fun j => (X.weights j).classes) X.iso Q (U.J.dual _)) (U.old_eq x h c)

theorem star_iff : U.installed.Star ↔ U.Star := by
  refine forall_congr' fun x => forall_congr' fun h => forall_congr' fun c => ?_
  unfold AubertRow.Star
  rw [U.old_eq x h c]
  rfl

theorem virtual_iff : U.installed.Virtual ↔ U.Virtual := by
  refine forall_congr' fun x => forall_congr' fun h => forall_congr' fun c => ?_
  unfold AubertRow.Virtual
  rw [U.old_eq x h c]
  rfl

/-- Compatibility is needed where the two prescriptions both apply. -/
def Overlap : Prop :=
  ∀ (x : Key K) h c, x.G.Tempered x.ψ → (U.source x h c).Assigned U.J

theorem assigned_iff : U.installed.Assigned ↔ U.Overlap := by
  constructor
  · intro ha x h c ht
    have e := ha x h c
    unfold AubertRow.Assigned at e
    rw [U.packet_eq x h c, U.extend_tempered ht] at e
    exact e
  · intro ho x h c
    unfold AubertRow.Assigned
    rw [U.packet_eq x h c]
    by_cases ht : x.G.Tempered x.ψ
    · rw [U.extend_tempered ht]
      exact ho x h c ht
    · rw [U.extend_new h c ht]
      exact ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

end Langlands.Endoscopy.Classification.PacketTable.AubertFamily
