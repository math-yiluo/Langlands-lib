import Langlands.Endoscopy.SimultaneousTransfer.LeviInvariants
import Langlands.Endoscopy.SimultaneousTransfer.EllipticDetection
import Langlands.Endoscopy.SimultaneousTransfer.CuspidalGluing

/-! # Proper detection and lifting from the individual Levis -/

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w z

namespace Layers.LeviData

variable {D : Diagram.{u,v,w}} {L : Layers D} {p : D.Proper}

/-- Elliptic inversion for the smaller diagram detects the kernel of its
transfer on cuspidal classes. -/
theorem ker (d : L.LeviData.{u,v,w,z} p) :
    ∀ x ∈ d.M.cuspidal, d.T x = 0 → x = 0 :=
  ellipticDetection d.M d.m d.inverse d.T d.transfer

/-- Local comparison and stable determination for the smaller diagram put
its fixed stable cuspidal target in the image of its cuspidal classes. -/
theorem onto (d : L.LeviData.{u,v,w,z} p) :
    d.M.cuspidalTarget ≤ d.M.cuspidal.map d.T :=
  @cuspidalGluing d.M d.m d.Ω d.topology d.label d.localComparison
    d.determines d.T d.transfer

/-- Detection on the invariant cuspidal subspace at `p`. -/
theorem detect (d : L.LeviData.{u,v,w,z} p) (a : (D.levi p).Q) (ha : a ∈ L.cusp p)
    (hz : ∀ i : L.Fiber p, L.transfer p i.val i.property a = 0) : a = 0 :=
  d.action.detect d.ker a ha hz

/-- Lifting of fixed stable cuspidal families over `p` to the invariant
cuspidal subspace. -/
theorem lift (d : L.LeviData.{u,v,w,z} p) (y : ∀ i : L.Fiber p, (D.stable i.val).Q)
    (hy : ∀ i, y i ∈ L.stableCusp i.val ⊓ D.fixed i.val) :
    ∃ a : L.cusp p, ∀ i : L.Fiber p, L.transfer p i.val i.property a.val = y i :=
  d.action.lift d.ker d.onto y hy

end Layers.LeviData

/-- Proper detection and proper lifting follow from elliptic inversion and
local comparison on the smaller diagram of each representative. -/
theorem properPieces : ProperPiecesStatement.{u,v,w,z} := by
  intro D L h
  refine ⟨fun p hp a ha hz => ?_, fun p hp y hy => ?_⟩
  · obtain ⟨d⟩ := h p hp
    exact d.detect a ha hz
  · obtain ⟨d⟩ := h p hp
    exact d.lift y hy

end Langlands.Endoscopy.SimultaneousTransfer
