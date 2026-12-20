import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # The two parabolics for a last-block cut -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification

universe u v w i g r o

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- The specified list of GL factors and residual key occur in an actual
packet presentation, with all good occurrences indexed. -/
def HasLevi (B : PacketTable.{u,v,w,i,g,r,o} K) (x y : Key K) {n : ℕ}
    (f : Fin n → B.C.Block) : Prop :=
  ∃ (p : B.Presentation x) (h : p.t = n), p.residual = y ∧
    ∀ j, p.gl (Fin.cast h.symm j) = f j

/-- Removing the last GL pair from a presentation with at least two blocks.
Only the multiset of the intermediate key is specified. -/
def LeviCutStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (p : B.Presentation x)
    (n : ℕ) (h : p.t = n + 2),
    let f := fun j : Fin (n+2) => p.gl (Fin.cast h.symm j)
    let keep := fun j : Fin (n+1) => f j.castSucc
    let last := fun _ : Fin 1 => f (Fin.last (n+1))
    ∀ y : Key K, x.G.SameFamily y.G →
      (∀ b, B.C.goodType (B.P p.residual).group b ↔ B.C.goodType (B.P y).group b) →
      (∀ b, B.C.goodType (B.P y).group b ↔ B.C.goodType (B.P x).group b) →
      (B.P y).blocks = (B.P p.residual).blocks + Finset.univ.val.map keep + Finset.univ.val.map keep →
      p.residual.G.degree < y.G.degree ∧ y.G.degree < x.G.degree ∧
      HasLevi B y p.residual keep ∧ HasLevi B x y last

end Langlands.Endoscopy.CoTempered
