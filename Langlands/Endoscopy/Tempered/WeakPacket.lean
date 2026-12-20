import Langlands.Endoscopy.Packet.Occurrence
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.Sigma

/-! # Component signs and combined packet characters at repeated real places -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization

universe i s t v l j

abbrev Bit := ZMod 2

/-- The simple ambient datum or its residual classical factor.
Use `special` for a determinant-one dual group. -/
structure Signs (I : Type i) where
  dim : I → ℕ
  mult : I → ℕ
  good : I → Prop
  special : Bool

namespace Signs
variable {I : Type i} [Fintype I] (D : Signs I)

def Active (i : I) : Prop := D.good i ∧ 0 < D.mult i

def raw : Submodule Bit (I → Bit) where
  carrier := {x | (∀ i, ¬ D.Active i → x i = 0) ∧
    (D.special = true → Packet.dimParity D.dim x = 0)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx, dx⟩ ⟨hy, dy⟩
    exact ⟨fun i hi => by simp [hx i hi, hy i hi], fun h => by rw [map_add, dx h, dy h, add_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx, dx⟩
    exact ⟨fun i hi => by simp [hx i hi], fun h => by rw [map_smul, dx h, smul_zero]⟩

/-- A scalar minus sign has determinant `(-1)^mult` on the multiplicity space. -/
def z (i : I) : Bit := if D.Active i then (D.mult i : Bit) else 0

def residual : Signs I := { D with mult := fun i => D.mult i % 2 }

/-- The component group is given by generators and relations. Even when `z`
is outside the determinant kernel we use only relations inside `raw`. -/
structure Presentation where
  S : Type s
  [add : AddCommGroup S]
  [module : Module Bit S]
  [finite : Finite S]
  project : D.raw →ₗ[Bit] S
  onto : Function.Surjective project
  zero : ∀ x, project x = 0 ↔ ∃ c : Bit, ∀ i, x.val i = c * D.z i

attribute [instance] Presentation.add Presentation.module Presentation.finite

/-- Restriction at the distinguished place keeps the determinant of each
multiplicity space. -/
def Identifies (G : D.Presentation.{i,s}) (U : D.Presentation.{i,t}) : Prop :=
  ∃! f : G.S ≃ₗ[Bit] U.S, ∀ x, f (G.project x) = U.project x

variable {D}

/-- A packet at a real place. Local character values use additive bits. -/
structure RealPacket (G : D.Presentation.{i,s}) where
  L : Type l
  [add : AddCommGroup L]
  [module : Module Bit L]
  members : Type j
  [finite : Fintype members]
  label : members → Module.Dual Bit L
  restrict : G.S →ₗ[Bit] L

attribute [instance] RealPacket.add RealPacket.module RealPacket.finite

variable {G : D.Presentation.{i,s}} {V : Type v} [Fintype V]

def RealPacket.pull (P : RealPacket G) (a : P.members) : Module.Dual Bit G.S :=
  (P.label a).comp P.restrict

/-- Rows record the parents of a local simple summand, after discarding
connected factors. A local scalar affects all rows at that place together. -/
structure Repetition (P : V → RealPacket.{i,s,l,j} G) where
  base : Finset V
  rows : V → Set (Finset I)
  scalar : ∀ v ∈ base, ∀ x, (P v).restrict (G.project x) = 0 →
    ∃ c : Bit, ∀ r ∈ rows v, ∑ i ∈ r, x.val i = c * ∑ i ∈ r, D.z i
  single : ∀ i, D.Active i → ∃ v ∈ base, {i} ∈ rows v
  pair : ∀ i j, i ≠ j → D.z i = 1 → D.z j = 1 →
    ∃ v ∈ base, ({i} ∈ rows v ∧ {j} ∈ rows v) ∨ {i,j} ∈ rows v
  separates : ∀ v ∈ base, ∀ y : (P v).L, y ≠ 0 → ∃ a, (P v).label a y ≠ 0
  trivial : ∀ v, ∃ a, (P v).pull a = 0
  copy : (Σ v : ↥base, (P v.val).members) ↪ V
  same : ∀ b, ∃ a, (P (copy b)).pull a = (P b.1.val).pull b.2

/-- The combined pairing, evaluated multiplicatively by sending one bit to minus one. -/
def Covers (P : V → RealPacket.{i,s,l,j} G) : Prop :=
  ∀ χ : Module.Dual Bit G.S, ∃ a : ∀ v, (P v).members, ∑ v, (P v).pull (a v) = χ

end Signs

/-- The same calculation applies to the Levi in both series and to the full
unitary parameter. The two sign presentations may live in different universes. -/
def WeakPacketStatement : Prop :=
  ∀ {I : Type i} [Fintype I] (D : Signs I) (G : D.Presentation.{i,s})
    (U : D.Presentation.{i,t}), D.Identifies G U ∧
    ∀ {V : Type v} [Fintype V] (P : V → Signs.RealPacket.{i,s,l,j} G),
      Nonempty (Signs.Repetition P) → Signs.Covers P

end Langlands.Endoscopy.Tempered.WeakGlobalization
