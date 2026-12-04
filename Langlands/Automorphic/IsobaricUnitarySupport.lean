import Langlands.Automorphic.IsobaricSupportLattice

/-! # Unitary local supercuspidal supports

A local supercuspidal support of isobaric data at a finite place is a multiset of
successor-rank labels `⟨r, π⟩`, with `π` a supercuspidal class of `GL_{r+1}(K)`.
This file names the supports all of whose classes are unitary, in the lattice form:
the integral lattice element of the support lies in the image of the free integral
lattice on unitary supercuspidal classes. Definition only.
-/

noncomputable section

set_option autoImplicit false

universe uK uV

namespace Langlands.Automorphic.IsobaricData

open Langlands.Correspondence

variable {p : ℕ} [Fact p.Prime]

/-- Every class of the local support `s` is unitary: the lattice element
`localSupportLattice K s` is the image under
`VirtualRepresentation.PadicSupercuspidal.includeUnitary K` of an element of the
free integral lattice on unitary supercuspidal classes of `K`. -/
def IsUnitarySupport (K : PadicField.{uK} p)
    (s : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)) : Prop :=
  ∃ a : VirtualRepresentation.PadicSupercuspidal.UnitaryLattice.{uK, uV} K,
    localSupportLattice K s = VirtualRepresentation.PadicSupercuspidal.includeUnitary K a

end Langlands.Automorphic.IsobaricData
