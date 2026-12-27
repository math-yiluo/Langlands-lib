import Langlands.Endoscopy.Classification.LateAssembly
import Langlands.Endoscopy.Classification.LocalAubertSignStatement

/-! # Positive auxiliary occurrences from the earlier tempered and Aubert rows -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket

universe u v w i g r o e l

namespace AuxiliaryPlace
variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (P : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N)

/-- A co-tempered row with its earlier tempered table and the Jordan reductions
for the Aubert sign identity. -/
structure DualRow where
  U : P.table.AubertFamily.{u,v,w,i,g,r,o,l} N
  co : P.key.G.CoTempered P.key.ψ
  assigned : (U.source P.key P.degree.le co).Assigned U.J
  bases : U.Bases
  reductions : U.Reductions bases
  tempered : P.table.PairingBijection (U.source P.key P.degree.le co).swap.original

namespace DualRow
variable {P} (R : P.DualRow.{u,v,w,i,g,r,o,e,l})

abbrev row := R.U.source P.key P.degree.le R.co

/-- The duals of the tempered labels for which the sign identity holds. -/
def positive : Set P.packet.Occ :=
  {π | ∃ j : R.row.swap.old.Occ,
    P.packet.label π = R.U.J.dual _ (R.row.swap.old.label j) ∧
    R.row.swap.old.pairing j
      ((P.table.P P.key).family.centralRelations.mkQ (P.table.P P.key).sArthur) =
        R.U.R.beta (P.table.P P.key).blocks * R.U.J.sign _ (R.row.swap.old.label j)}

def place : AuxiliaryPlace s k N := { P with positive := R.positive }

def Full : Prop :=
  R.positive = Set.univ ∧ Function.Bijective P.packet.pairing ∧
    Function.Surjective P.character

end DualRow
end AuxiliaryPlace

namespace PacketTable.SimpleLifts.Places
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} (T : D.Places)

abbrev Rows := ∀ a, (T.aux a).DualRow.{u,v,w,i,g,r,o,e,l}

/-- Keep the fields, primes, packet tables, parents and tests and install
the sign-defined subsets of their occurrences. -/
def withSigns (R : T.Rows.{u,v,w,i,g,r,o,e,l}) : D.Places :=
  { T with
    aux := fun a => (R a).place
    tame := fun a => ⟨(T.tame a).distinct, (T.tame a).small, (T.tame a).constituents⟩ }

end PacketTable.SimpleLifts.Places

def LatePositiveStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} (T : D.Places)
    (R : T.Rows.{u,v,w,i,g,r,o,e,l}),
    (∀ a, (R a).Full) ∧ (T.withSigns R).LocalGeneration

end Langlands.Endoscopy.Classification
