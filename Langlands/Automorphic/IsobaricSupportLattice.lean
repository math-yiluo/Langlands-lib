import Langlands.Automorphic.IsobaricLocalSupport
import Langlands.VirtualRepresentation.Supercuspidal.Support

/-! # Integral lattice encoding of an isobaric local support

The local supercuspidal supports attached to isobaric data by
`IsobaricData.HasLocalSupercuspidalSupport` are multisets of successor-rank
labels `⟨r, π⟩`, where `π` is a genuine supercuspidal class of `GL_{r+1}(K)`.
This file identifies these labels with the positive-rank cuspidal data of the
canonical topology of `K` and encodes such a multiset as an element of the
free integral supercuspidal lattice `PadicSupercuspidal.Lattice K`, retaining
every multiplicity. Definitions only.
-/

noncomputable section

set_option autoImplicit false

universe uK uV

namespace Langlands.Automorphic.IsobaricData

open Langlands.Correspondence

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)

/-- Successor-rank support labels `⟨r, π⟩`, with `π` a supercuspidal class of
`GL_{r+1}(K)`, are equivalent to positive-rank cuspidal data: the forward map is
`supercuspidalSupportDatum` (rank `r + 1`, same class), and the inverse writes
the positive rank as a successor. -/
def supportDatumEquiv :
    (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat) ≃
      K.canonicalTopologicalData.CuspidalDatum.{uV, uK} where
  toFun := supercuspidalSupportDatum K
  invFun := fun d => by
    rcases d with ⟨n | n, hn, c⟩
    · exact (Nat.not_lt_zero _ hn).elim
    · exact ⟨n, c⟩
  left_inv := by
    rintro ⟨r, c⟩
    rfl
  right_inv := by
    rintro ⟨n | n, hn, c⟩
    · exact (Nat.not_lt_zero _ hn).elim
    · rfl

/-- The lattice element of a local support multiset: the sum, over all occurrences
`⟨r, π⟩` with multiplicity, of the basis element of the class `π` of rank `r + 1`
in the free integral supercuspidal lattice of `K`. It is
`PadicField.TopologicalData.supportLattice` after relabeling by
`supercuspidalSupportDatum`. -/
def localSupportLattice :
    Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat) →+
      VirtualRepresentation.PadicSupercuspidal.Lattice.{uK, uV} K :=
  (K.canonicalTopologicalData.supportLattice).comp
    (Multiset.mapAddMonoidHom (supercuspidalSupportDatum K))

end Langlands.Automorphic.IsobaricData
