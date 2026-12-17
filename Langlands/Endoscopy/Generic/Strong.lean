import Langlands.Endoscopy.Packet.Pairing
import Langlands.Representation.Whittaker.Algebraic
import Mathlib.Analysis.Complex.Basic

/-! # The strong generic member property of a paired packet -/

namespace Langlands.Endoscopy.Generic

universe i s g v r

/-- The unique generic member has the trivial character. Uniqueness ranges over
all generic members, independently of the character condition. -/
def Strong {I : Type i} {S : Type s} (generic : I → Prop) (pairing : I → S → ℂ) : Prop :=
  ∃ a, generic a ∧ (∀ b, generic b → b = a) ∧ ∀ x, pairing a x = 1

/-- The property on smooth modules at a finite place for a subgroup and character
representing the chosen Whittaker datum. -/
def SmoothStrong {I : Type i} {S : Type s} {G : Type g} [Group G]
    (U : Subgroup G) (χ : U →* ℂˣ) {V : I → Type v}
    [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (π : ∀ a, Representation ℂ G (V a)) (pairing : I → S → ℂ) : Prop :=
  Strong (fun a => Nontrivial (Whittaker.functionals U χ (π a))) pairing

/-- For topologized smooth globalizations use the continuous part of the dual. -/
def ContinuousStrong {I : Type i} {S : Type s} {G : Type g} [Group G]
    (U : Subgroup G) (χ : U →* ℂˣ) {V : I → Type v}
    [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)] [∀ a, TopologicalSpace (V a)]
    (π : ∀ a, Representation ℂ G (V a)) (pairing : I → S → ℂ) : Prop :=
  Strong (fun a => ∃ ℓ : Whittaker.functionals U χ (π a),
    ℓ.val ≠ 0 ∧ Continuous ℓ.val) pairing

/-- Specialization to a paired packet with additive component group and a
smooth representative for each irreducible label. -/
def PacketStrong {Irr : Type r} {B : Type s} [AddCommGroup B]
    (P : Packet.PairedPacket.{r,s,i} Irr B) {G : Type g} [Group G]
    (U : Subgroup G) (χ : U →* ℂˣ) {V : Irr → Type v}
    [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (π : ∀ a, Representation ℂ G (V a)) : Prop :=
  SmoothStrong U χ (V := fun a : P.Occ => V (P.label a))
    (fun a => π (P.label a)) (fun a x => P.pairing a x)

end Langlands.Endoscopy.Generic
