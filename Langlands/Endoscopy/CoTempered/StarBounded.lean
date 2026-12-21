import Langlands.Endoscopy.Classification.LocalSystem
import Langlands.Endoscopy.CoTempered.TableSpectrum

/-! # Restricting the packet assignment by standard degree -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical
universe u v w i g r o a

namespace StarBounded
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (N : ℕ)

/-- Keep exactly those occurrences in the degree range of the induction. -/
def table : PacketTable.{u,v,w,i,g,r,o} K :=
  { B with packet := fun x => {
      Occ := {_j : (B.packet x).Occ // x.G.degree ≤ N}
      label := fun j => (B.packet x).label j.val
      pairing := fun j => (B.packet x).pairing j.val } }

variable {B N} {x : Key K}

/-- All parabolic data are unchanged, even above the bound. -/
def presentation (B : PacketTable.{u,v,w,i,g,r,o} K) (N : ℕ) (x : Key K) :
    (table B N).Presentation x ≃ B.Presentation x where
  toFun p := ⟨p.residual, p.same, p.t, p.gl, p.selfDual, p.balance, p.boundary,
    p.empty, p.blocks, p.places, p.keeps, p.inserts⟩
  invFun p := ⟨p.residual, p.same, p.t, p.gl, p.selfDual, p.balance, p.boundary,
    p.empty, p.blocks, p.places, p.keeps, p.inserts⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (p : (table B N).Presentation x)

def weyl (z : p.Weyl) : (presentation B N x p).Weyl := ⟨z.flip, z.perm, z.preserves⟩

def word (z : p.Word) : (presentation B N x p).Word := ⟨weyl p z.toWeyl, z.s₀⟩

/-- Forget the bound on an occurrence witnessing support. -/
def rep (c : p.Class) : (presentation B N x p).Class :=
  ⟨c.val, by obtain ⟨j,h⟩ := c.property; exact ⟨j.val,h⟩⟩

variable (N) (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)

/-- Preserve every transfer choice, including both factor keys. -/
def transfer : PacketTable.Transfers.{u,v,w,i,g,r,o,a} (table B N) where
  gl x := let A := D.gl x
          ⟨A.glGroup, A.rep, A.extension, A.twist, A.intertwines, A.Embedding,
            A.principal, A.matching⟩
  transfer := D.transfer
  choice x s := let A := D.choice x s
                ⟨⟨A.pos.key, A.pos.factor, A.pos.eq⟩, ⟨A.neg.key, A.neg.factor, A.neg.eq⟩,
                  A.xi, A.induced⟩

/-- Use the original operators at the underlying classes. -/
def operators (R : D.Operators) : (transfer N D).Operators where
  linear := ⟨R.linear.group, R.linear.rep⟩
  model p := R.model (presentation B N _ p)
  lift p z := R.lift (presentation B N _ p) (weyl p z)
  adm p c := R.adm (presentation B N _ p) (rep p c)
  normalized p z c := R.normalized (presentation B N _ p) (weyl p z) (rep p c)
  extension p z s c := R.extension (presentation B N _ p) (weyl p z) s (rep p c)

/-- The assignment with no occurrences above `N`. -/
def cut (L : LocalSystem.{u,v,w,i,g,r,o,a} W) : LocalSystem.{u,v,w,i,g,r,o,a} W where
  table K := table (L.table K) N
  presents := L.presents
  transfer K := transfer N (L.transfer K)
  ops K := operators N (L.transfer K) (L.ops K)

end StarBounded

/-- The same scalar assertion holds for the restricted assignment at every
key within the bound, and every tempered table occurrence is in range. -/
def StarBoundedStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (N : ℕ) (K : Option (Quadratic W)),
    (∀ σ : TableOcc ((StarBounded.cut N L).table K), σ.key.G.degree ≤ N) ∧
    ∀ x : Key K, x.G.degree ≤ N →
      (((StarBounded.cut N L).ops K).Scalar x ↔ (L.ops K).Scalar x)

end Langlands.Endoscopy.CoTempered
