import Langlands.Endoscopy.Classification.ProperFactorPair
import Langlands.Endoscopy.Classification.ProperFactorDescent

/-! # Ordered factor presentations at a single removed pair -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet Packet.BlockProjection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {s : A (B.P x).I} {t : A (B.P y).I} {b : B.C.Block} {δ : ZMod 2}

/-- The presentation on the growing side uses the single block `b` after
that side's twist. The other factor is identified at the level of keys. -/
inductive FactorPair (D : B.Transfers.{u,v,w,i,g,r,o,a}) {x y : Key K}
    (s : A (B.P x).I) (t : A (B.P y).I) (b : B.C.Block) where
  | pos (q : B.Presentation (D.choice x s).pos.key) (one : q.t = 1)
      (lower : (D.choice y t).pos.key = q.residual)
      (twist : ∀ k, q.gl k = B.C.twist (D.choice x s).pos.factor.eta b)
      (carry : (D.choice y t).neg.key = (D.choice x s).neg.key)
  | neg (q : B.Presentation (D.choice x s).neg.key) (one : q.t = 1)
      (lower : (D.choice y t).neg.key = q.residual)
      (twist : ∀ k, q.gl k = B.C.twist (D.choice x s).neg.factor.eta b)
      (carry : (D.choice y t).pos.key = (D.choice x s).pos.key)

namespace FactorPair
variable (A : D.FactorPair s t b)

def side : ZMod 2 := match A with
  | .pos .. => 0
  | .neg .. => 1

def key : Key K := match A with
  | .pos .. => (D.choice x s).pos.key
  | .neg .. => (D.choice x s).neg.key

def presentation : B.Presentation A.key := match A with
  | .pos q .. => q
  | .neg q .. => q

theorem one : A.presentation.t = 1 := by cases A <;> assumption

theorem degree : A.key.G.degree ≤ x.G.degree := by
  have h := ((localFactors B).2.2 D x s).1
  cases A with
  | pos => exact (Nat.le_add_right _ _).trans h.le
  | neg => exact (Nat.le_add_left _ _).trans h.le

theorem smaller (hn : (B.P x).family.centralRelations.mkQ s ≠ 0) : A.key.G.Smaller x.G := by
  have h := ((localFactors B).2.2 D x s).2.1 hn
  cases A with
  | pos => exact h.1
  | neg => exact h.2

theorem residual_smaller : A.presentation.residual.G.Smaller x.G :=
  lt_of_lt_of_le (A.presentation.proper (A.one.symm ▸ Nat.one_pos)).smaller A.degree

/-- Only at the zero class can the changing factor require its own
full-degree assignment. At smaller degree compatibility suffices. -/
theorem realizes (R : D.Operators) (lower : ∀ z : Key K, z.G.Smaller x.G → R.Compatible z)
    (top : (B.P x).family.centralRelations.mkQ s = 0 → A.key.G.degree = x.G.degree →
      ∃ N, R.Realizes A.presentation N) : ∃ N, R.Realizes A.presentation N := by
  rcases A.degree.lt_or_eq with hl | he
  · exact lower A.key hl A.presentation
  apply top _ he
  by_contra hn
  exact (Nat.ne_of_lt (A.smaller hn)) he

end FactorPair

/-- Alignment of the fixed ordered choices and the rank condition at the
split even endpoint, imposed only on the side where a pair is removed. -/
structure PairAlignment (D : B.Transfers.{u,v,w,i,g,r,o,a}) {x y : Key K}
    (s : A (B.P x).I) (t : A (B.P y).I) (b : B.C.Block) (δ : ZMod 2) : Prop where
  pos : (D.choice x s).pos.Aligned (D.choice y t).pos
  neg : (D.choice x s).neg.Aligned (D.choice y t).neg
  boundary : (if δ = 0 then (D.choice y t).pos.key else (D.choice y t).neg.key).G =
    Index.splitEven 0 → B.C.dim b ≠ 1

theorem PairAlignment.pair (F : B.FactorCatalog) {p : B.Presentation x} (ht : p.t = 1)
    (j : Fin p.t) (hs : p.Together s δ)
    (A : D.PairAlignment s (project p.keep s) (p.gl j) δ) :
    ∃ Z : D.FactorPair s (project p.keep s) (p.gl j), Z.side = δ := by
  have he := A.boundary
  have hm := hs.minus
  have hp := hs.plus
  by_cases hd : δ = 0
  · rw [ite_eq_left hd] at he hp hm
    rw [add_zero] at hm
    obtain ⟨q,hq,h₁,tw⟩ := A.pos.growing F ht j hp he
    exact ⟨.pos q h₁ hq.symm tw (A.neg.unchanged F hm),hd.symm⟩
  rw [ite_eq_right hd] at he hp hm
  rw [add_zero] at hp
  obtain ⟨q,hq,h₁,tw⟩ := A.neg.growing F ht j hm he
  have aux : ∀ ε : ZMod 2, ε ≠ 0 → 1 = ε := by decide
  exact ⟨.neg q h₁ hq.symm tw (A.pos.unchanged F hp),aux δ hd⟩

end Langlands.Endoscopy.Classification.PacketTable.Transfers

namespace Langlands.Endoscopy.Classification.LocalSystem
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {L : LocalSystem.{u,v,w,i,g,r,o,a} W} {G : Index (Quadratic W)}

/-- The compatibility used on the changing factor comes from just the
proper degree induction input. -/
theorem WordPacket.compatible (lower : ∀ H : Index (Quadratic W), H.Smaller G →
    ∀ φ, L.WordPacket H φ) (z : Key K) (hz : z.G.Smaller G) : (L.row.ops K).Compatible z := by
  obtain ⟨H,rfl,φ⟩ := z
  exact (lower H hz φ).relations.2.1

end Langlands.Endoscopy.Classification.LocalSystem
