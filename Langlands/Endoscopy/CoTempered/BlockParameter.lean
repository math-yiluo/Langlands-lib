import Langlands.Endoscopy.CoTempered.StandardParameter
import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Endoscopy.Parameter.WeilParity

/-! # The virtual character of the blocks removed in the good-parity reduction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure

universe u t v k i g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}

/-- The identity or the chosen outer action on the Weil group. -/
def blockAction (c : Option (QuadraticWeilLift F E)) (w : weilSubgroup F E) : weilSubgroup F E :=
  match c with
  | none => w
  | some s => s.action w

/-- Representatives of the catalog blocks over the common Weil group, with
conjugate duality on both special linear factors as well as the Weil variable. -/
structure BlockParameters (B : PacketTable.{t,v,k,i,g,r,o} K)
    (c : Option (QuadraticWeilLift F E)) where
  rep : ∀ b : B.C.Block, ARep nonarchimedean (weilSubgroup F E) (B.C.dim b)
  dual : ∀ b w d a, Matrix.trace ((rep (B.C.dualConj b)).val ((w,d),a)).val =
    Matrix.trace ((rep b).val (((blockAction c w)⁻¹,d⁻¹),a⁻¹)).val

namespace BlockParameters
variable {B : PacketTable.{t,v,k,i,g,r,o} K} {c : Option (QuadraticWeilLift F E)}
    (C : BlockParameters B c)

/-- The L-representation associated to one block, with its degree. -/
def piece (b : B.C.Block) : Piece F E := ⟨B.C.dim b, associatedArtinRep (C.rep b)⟩

/-- The local matrices at a key and the common representatives give the same
characters in the specified Weil coordinates. -/
def Compatible (x : Key K) (e : x.G.Weil ≃ₜ* ↥(weilSubgroup F E)) : Prop :=
  ∀ b ∈ (B.P x).blocks, ∀ w d a,
    Matrix.trace ((B.block x.G x.field_eq b).val ((w,d),a)).val =
      Matrix.trace ((C.rep b).val ((e w,d),a)).val

/-- The L-representation at the norm diagonal of the key's A-parameter. -/
def AtKey (x : Key K) (e : x.G.Weil ≃ₜ* ↥(weilSubgroup F E)) {n : ℕ}
    (φ : LRep nonarchimedean (weilSubgroup F E) n) : Prop :=
  ∃ ψ, aClassOf ψ = x.ψ.val ∧ ∀ w d,
    Matrix.trace (ψ.val ((w,d),(artinNorm F E).diagonal (e w))).val = character φ (e w,d)

end BlockParameters

/-- Removing paired blocks changes the associated L-character by their GL character
and its conjugate dual. The multiset `d` is the removed half, with multiplicity. -/
def BlockParameterStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {c : Option (QuadraticWeilLift F E)}
    (C : BlockParameters B c) (x y : Key K)
    (e : x.G.Weil ≃ₜ* ↥(weilSubgroup F E)) (f : y.G.Weil ≃ₜ* ↥(weilSubgroup F E))
    (d : Multiset B.C.Block) {n m b : ℕ}
    (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (ρ : LRep nonarchimedean (weilSubgroup F E) m)
    (β : LRep nonarchimedean (weilSubgroup F E) b),
    B.Presents x → B.Presents y → C.Compatible x e → C.Compatible y f →
    BlockParameters.AtKey x e φ → BlockParameters.AtKey y f ρ →
    (B.P x).blocks = d + (B.P y).blocks + d.map B.C.dualConj →
    Realizes β (d.map C.piece) →
    ∀ z, character φ z - character ρ z = character β z + character (reflect c β) z

end Langlands.Endoscopy.CoTempered
