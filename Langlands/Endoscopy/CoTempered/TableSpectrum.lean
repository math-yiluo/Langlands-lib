import Langlands.Endoscopy.CoTempered.JacquetSpectrum
import Langlands.Endoscopy.Classification.LocalPackets

/-! # The Jacquet spectrum of the tempered occurrences of a packet table

The representations are the occurrences of a packet table at tempered keys of good parity. The
ambient labels are the irreducible classes of the groups of the table in all ranks. Blocks are
recorded by a supplied labeling by a class and a length, and the generator values are the
values of the pairing at the generators.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe t v k i g r o w

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}

/-- A labeling of the blocks of every key of a packet table by a class in `W` and a length. -/
structure TableLabels (B : PacketTable.{t,v,k,i,g,r,o} K) (W : Type w) where
  /-- The class and the length of a block. -/
  label : ∀ x : Key K, (B.P x).I → W × ℕ

/-- An occurrence of a packet table at a tempered key of good parity. -/
structure TableOcc (B : PacketTable.{t,v,k,i,g,r,o} K) where
  /-- The key. -/
  key : Key K
  /-- The parameter of the key is tempered. -/
  tempered : key.G.Tempered key.ψ
  /-- All blocks have good parity. -/
  good : (B.P key).bad = 0
  /-- The occurrence in the packet of the key. -/
  occ : (B.packet key).Occ

/-- The irreducible classes of the groups of a packet table, in all ranks. -/
abbrev TableIrr (B : PacketTable.{t,v,k,i,g,r,o} K) := Σ H : B.C.G, B.S.Irr H

namespace TableOcc
variable {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} (L : TableLabels B W)

/-- The blocks of the parameter, with multiplicity. -/
def param (z : TableOcc B) : Multiset (W × ℕ) := Finset.univ.val.map (L.label z.key)

/-- The value of the pairing at a generator carrying the label `(c, e)`, and `1` at a label
that is not a block. -/
def gen (z : TableOcc B) (c : W) (e : ℕ) : ℂ :=
  if h : ∃ j, L.label z.key j = (c, e) then B.sign z.key z.occ (Packet.e h.choose) else 1

/-- The ambient label: the group of the key and the irreducible class of the occurrence. -/
def code (z : TableOcc B) : TableIrr B := ⟨(B.P z.key).group, (B.packet z.key).label z.occ⟩

theorem mem_param {z : TableOcc B} {c : W} {e : ℕ} :
    (c, e) ∈ param L z ↔ ∃ j, L.label z.key j = (c, e) := by
  simp [param]

theorem gen_of_label {z : TableOcc B} (hs : ∀ j j', L.label z.key j = L.label z.key j' →
    B.sign z.key z.occ (Packet.e j) = B.sign z.key z.occ (Packet.e j')) (j : (B.P z.key).I) :
    gen L z (L.label z.key j).1 (L.label z.key j).2 = B.sign z.key z.occ (Packet.e j) := by
  have h : ∃ j', L.label z.key j' = ((L.label z.key j).1, (L.label z.key j).2) := ⟨j, rfl⟩
  unfold gen
  split_ifs
  exact hs _ _ h.choose_spec

end TableOcc

/-- The Jacquet spectrum of a packet table, for a supplied block labeling, an injective
ambient labeling of the tempered occurrences, and supplied Jacquet operators on the ambient
labels. -/
def tableSpectrum (B : PacketTable.{t,v,k,i,g,r,o} K) {W : Type w} (L : TableLabels B W)
    (hcode : Function.Injective (TableOcc.code (B := B)))
    (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) : JacquetSpectrum W where
  Rep := TableOcc B
  param := TableOcc.param L
  gen := TableOcc.gen L
  U := TableIrr B
  code := ⟨TableOcc.code, hcode⟩
  jac := jac

end Langlands.Endoscopy.CoTempered
