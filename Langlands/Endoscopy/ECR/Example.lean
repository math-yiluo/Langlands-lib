import Langlands.Endoscopy.ECR.Relations

/-! # A two-point model of both orthogonal support conditions -/

noncomputable section
namespace Langlands.Endoscopy.ECR.Example
open Packet

/-- Sizes of the formal parameter multisets in this model. -/
def size : Kind → ℕ
  | .evenO => 2
  | .symplectic => 1
  | _ => 0

/-- A single block class of dimensions `(1,1)`, with trivial twisting. -/
abbrev catalog : Catalog.{0,0,0} where
  U := Unit
  conjugate := MulEquiv.refl _
  character η := η = 1
  conjugateSymplectic _ := False
  G := Kind
  kind := id
  Block := Unit
  lDim _ := 1
  arthurDim _ := 1
  lPos _ := Nat.one_pos
  arthurPos _ := Nat.one_pos
  dualConj := id
  twist _ := id
  det _ := 1
  goodType _ _ := True
  belongs G B := B.card = size G

/-- Repeat the unique good block on the given index set. -/
abbrev param (G : Kind) (I : Type) [Fintype I] (h : Fintype.card I = size G) :
    Parameter.{0,0,0,0} catalog where
  group := G
  I := I
  block _ := ()
  bad := 0
  good _ := trivial
  other := by simp
  admissible := by
    change Multiset.card (catalog.expand 0 (fun _ : I => ())) = size G
    simpa [Catalog.expand, Multiset.card_map] using h

abbrev ambient := param .evenO Bool Fintype.card_bool
abbrev singleton := param .symplectic Unit (by simp [size])
abbrev empty := param .oddSO Empty (by simp [size])

/-- The two components are singletons in the orthogonal case. -/
abbrev spectrum : Spectrum.{0,0,0,0,0} catalog where
  Point _ := Bool
  inIdentity G x := G ≠ Kind.evenO ∨ x = false
  connected _ h _ := Or.inl h
  test _ _ := True
  Irr _ := Bool
  theta _ j f := if j then f.val false - f.val true else f.val false + f.val true

/-- The two normalized point masses, one on each component. -/
def point (G : Kind) (b : Bool) : spectrum.Test G :=
  ⟨fun x => if (x : Bool) = b then 1 else 0, trivial⟩

def atIdentity (G : Kind) : spectrum.ConnectedTest G :=
  ⟨point G false, fun _ hx => ite_eq_right (fun h => hx (Or.inr h))⟩

/-- The sign character on the additive group of order two. -/
def sign : AddChar (ZMod 2) ℂ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := ite_eq_left rfl
  map_add_eq_mul' := by
    have cases₂ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    intro x y
    rcases cases₂ x with rfl | rfl <;> rcases cases₂ y with rfl | rfl <;>
      simp [CharTwo.add_self_eq_zero]

/-- The two extensions have pairings one and sign of the descended determinant. -/
def packet : Spectrum.PacketAt.{0,0,0,0,0,0,0} spectrum ambient where
  Occ := Bool
  label := id
  pairing j := if j then sign.compAddMonoidHom (ambient.family.evenDet (by
    change dimParity (fun _ : Bool => 1) (z Bool) = 0
    simp [dimParity, z, CharTwo.add_self_eq_zero])).toAddMonoidHom else 1

def trivialPacket (P : Parameter.{0,0,0,0} catalog) :
    Spectrum.PacketAt.{0,0,0,0,0,0,0} spectrum P where
  Occ := Unit
  label _ := false
  pairing _ := 1

/-- A factor with the trivial character. -/
abbrev factor {B : Multiset catalog.Block} (Q : Parameter.{0,0,0,0} catalog)
    (h : Q.blocks = B) : ambient.Factor B where
  eta := 1
  isCharacter := rfl
  selfDual _ := by simp
  symplectic h := by cases h
  unitary h := by cases h
  param := Q
  twisted := by simpa [show catalog.twist 1 = id from rfl] using h

/-- Both blocks stay on the positive side. -/
abbrev innerSplit : ambient.Split 0 where
  pos := factor ambient (by simp [Parameter.blocks, Catalog.expand, Parameter.plus])
  neg := factor empty (by simp [Parameter.blocks, Catalog.expand, Parameter.minus, empty, param])

/-- Exactly one of the two occurrences is selected. -/
def outer : A ambient.I := e true

abbrev outerSplit : ambient.Split outer where
  pos := factor singleton (by
    simp [Parameter.blocks, Catalog.expand, Parameter.plus, singleton, param, ambient,
      outer, e, Finset.filter_insert, Multiset.filter_singleton])
  neg := factor singleton (by
    simp [Parameter.blocks, Catalog.expand, Parameter.minus, singleton, param, ambient,
      outer, e, Finset.filter_insert, Multiset.filter_singleton])

/-- The embedding records which component to use. -/
abbrev transfer : Transfer.{0,0,0,0,0,0} spectrum where
  Embedding _ _ _ := Bool
  induced _ H _ η ν b := η = 1 ∧ ν = 1 ∧ b = decide ((H : Kind) = Kind.symplectic)
  matching _ _ _ b f t := f.val b = ∑ x : Bool, ∑ y : Bool, t (x,y)

abbrev innerData : Endoscopic.{0,0,0,0,0,0,0,0,0} spectrum ambient 0 where
  split := innerSplit
  posPacket := packet
  negPacket := trivialPacket empty
  transfer := transfer
  xi := false
  induced := ⟨rfl, rfl, rfl⟩

abbrev outerData : Endoscopic.{0,0,0,0,0,0,0,0,0} spectrum ambient outer where
  split := outerSplit
  posPacket := trivialPacket singleton
  negPacket := trivialPacket singleton
  transfer := transfer
  xi := true
  induced := ⟨rfl, rfl, rfl⟩

def principal : Principal.{0,0,0,0,0,0,0,0} spectrum ambient where
  Coset := Unit
  test _ := True
  extendedTheta f := f.val ()
  Embedding := Unit
  principal := ()
  matching _ f h := f.val () = h.val.val false

/-- Concrete terms with the support and matching constraints built into their types. -/
def innerWitness : {p : spectrum.Test ambient.group × innerData.Tests //
    spectrum.Support ambient 0 p.1 ∧ innerData.Matches p.1 p.2} := by
  refine ⟨⟨point .evenO false, atIdentity .evenO, atIdentity .oddSO⟩, ?_, ?_⟩
  · exact fun _ => ⟨fun _ => (atIdentity .evenO).property,
      fun h => (h (Submodule.zero_mem _)).elim⟩
  · change (1 : ℂ) = ∑ x : Bool, ∑ y : Bool,
      (if x = false then (1 : ℂ) else 0) * (if y = false then (1 : ℂ) else 0)
    simp

def outerWitness : {p : spectrum.Test ambient.group × outerData.Tests //
    spectrum.Support ambient outer p.1 ∧ outerData.Matches p.1 p.2} := by
  refine ⟨⟨point .evenO true, atIdentity .symplectic, atIdentity .symplectic⟩, ?_, ?_⟩
  · have hn : outer ∉ ambient.family.plus := by
      change ¬ dimParity (fun _ : Bool => 1) (e true) = 0
      simp [dimParity, e]
    refine fun _ => ⟨fun h => (hn h).elim, fun _ x hx => ?_⟩
    change Kind.evenO ≠ Kind.evenO ∨ x = false at hx
    rcases hx with h | rfl
    · exact (h rfl).elim
    · rfl
  · change (1 : ℂ) = ∑ x : Bool, ∑ y : Bool,
      (if x = false then (1 : ℂ) else 0) * (if y = false then (1 : ℂ) else 0)
    simp

/-- Specializations of the identities, with all test functions still quantified. -/
def FiniteRelationsStatement : Prop :=
  ECR1Statement packet principal ∧ ECR2Statement packet innerData ∧
  ECR2Statement packet outerData ∧ IndependenceStatement innerData ∧
  IndependenceStatement outerData

end Langlands.Endoscopy.ECR.Example
