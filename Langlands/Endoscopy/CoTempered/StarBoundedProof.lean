import Langlands.Endoscopy.CoTempered.StarBounded

/-! # Transport of the scalar relation through a degree restriction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical
universe u v w i g r o a

namespace StarBounded
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {N : ℕ} {x : Key K}

/-- The occurrence equivalence in the specified range. -/
def occ (B : PacketTable.{u,v,w,i,g,r,o} K) (hx : x.G.degree ≤ N) :
    ((table B N).packet x).Occ ≃ (B.packet x).Occ where
  toFun j := j.val
  invFun j := ⟨j, hx⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (p : (table B N).Presentation x) (hx : x.G.degree ≤ N)

include hx in
theorem residual_le : p.residual.G.degree ≤ N :=
  (Nat.le.intro p.balance.symm).trans hx

/-- The identical equivalence on occurrences marked by a summand. -/
def marked (B : PacketTable.{u,v,w,i,g,r,o} K) (hx : x.G.degree ≤ N)
    (M : (B.S.Irr (B.P x).group) → Type o) :
    (Σ j : ((table B N).packet x).Occ, M (((table B N).packet x).label j)) ≃
      (Σ j : (B.packet x).Occ, M ((B.packet x).label j)) where
  toFun j := ⟨j.1.val,j.2⟩
  invFun j := ⟨⟨j.1,hx⟩,j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Adjoin bounds to the two occurrence sets. -/
def restrictCounts (C : (presentation B N x p).Counts) : p.Counts where
  Summand := C.Summand
  finiteSummand := C.finiteSummand
  label := C.label
  matchOcc := (marked B (residual_le p hx) C.Summand).trans
    (C.matchOcc.trans (occ B hx).symm)
  preserves j := C.preserves ⟨j.1.val, j.2⟩

/-- Forget bounds at both ends of the correspondence. -/
def restoreCounts (C : p.Counts) : (presentation B N x p).Counts where
  Summand := C.Summand
  finiteSummand := C.finiteSummand
  label := C.label
  matchOcc := (marked B (residual_le p hx) C.Summand).symm.trans
    (C.matchOcc.trans (occ B hx))
  preserves j := C.preserves ⟨⟨j.1,residual_le p hx⟩, j.2⟩

variable {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators)

set_option maxHeartbeats 1000000 in
theorem restrictRealizes (C : (presentation B N x p).Counts)
    (h : R.Realizes (presentation B N x p) C) :
    (operators N D R).Realizes p (restrictCounts p hx C) := by
  obtain ⟨⟨F⟩, hs⟩ := h
  exact ⟨⟨fun c => F (rep p c)⟩, fun j s => hs ⟨j.1.val,j.2⟩ s⟩

def restoreRep (c : (presentation B N x p).Class) : p.Class :=
  ⟨c.val, by obtain ⟨j,h⟩ := c.property; exact ⟨⟨j,residual_le p hx⟩,h⟩⟩

set_option maxHeartbeats 2000000 in
theorem restoreRealizes (C : p.Counts) (h : (operators N D R).Realizes p C) :
    R.Realizes (presentation B N x p) (restoreCounts p hx C) := by
  obtain ⟨⟨F⟩, hs⟩ := h
  exact ⟨⟨fun c => F (restoreRep p hx c)⟩, fun j s => hs ⟨⟨j.1,residual_le p hx⟩,j.2⟩ s⟩

include hx in
set_option maxHeartbeats 1000000 in
theorem scalar : (operators N D R).Scalar x ↔ R.Scalar x := by
  constructor
  · intro h q
    let p := (presentation B N x).symm q
    obtain ⟨C,hF,hA⟩ := h p
    refine ⟨restoreCounts p hx C, restoreRealizes p hx R C hF, ?_⟩
    intro z j
    exact hA ⟨⟨z.flip,z.perm,z.preserves⟩,z.s₀⟩ ⟨⟨j.1,residual_le p hx⟩,j.2⟩
  · intro h p
    obtain ⟨C,hF,hA⟩ := h (presentation B N x p)
    refine ⟨restrictCounts p hx C, restrictRealizes p hx R C hF, ?_⟩
    intro z j
    exact hA (word p z) ⟨j.1.val,j.2⟩

end StarBounded

theorem starBounded : StarBoundedStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ L N K
  exact ⟨fun σ => σ.occ.property, fun _ hx => StarBounded.scalar hx (L.ops K)⟩

end Langlands.Endoscopy.CoTempered
