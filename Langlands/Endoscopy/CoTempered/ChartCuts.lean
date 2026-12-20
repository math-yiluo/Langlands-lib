import Langlands.Endoscopy.CoTempered.LeviCut
import Langlands.Endoscopy.CoTempered.PacketCharts

/-! # Realizations of a cut of packet charts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification

universe u v w i g r o a

namespace PacketCoordinates
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    (Y : A.Charts R G)

/-- An abstract stage with its actual packet presentation retained. The indices
allow two consecutive stages to share a single packet level. -/
inductive FromChart (x : Key K) (p : B.Presentation x) :
    ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ},
      Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t → Prop where
  | model (hx : InRange G x) (P) : (Y x hx p).models P → FromChart x p P

/-- Existence of a parameter in the table for the retained multiset. -/
def MiddleKeys (B : PacketTable.{u,v,w,i,g,r,o} K) (G : Index (Quadratic W)) : Prop :=
  ∀ (x : Key K), InRange G x → ∀ (p : B.Presentation x) (t : ℕ) (h : p.t = t+2),
    let keep := fun j : Fin (t+1) => p.gl (Fin.cast h.symm j.castSucc)
    ∃ y : Key K, x.G.SameFamily y.G ∧
      (∀ b, B.C.goodType (B.P p.residual).group b ↔ B.C.goodType (B.P y).group b) ∧
      (∀ b, B.C.goodType (B.P y).group b ↔ B.C.goodType (B.P x).group b) ∧
      (B.P y).blocks = (B.P p.residual).blocks + Finset.univ.val.map keep + Finset.univ.val.map keep

/-- Normalized GL actions on the direct inductions with at least two blocks. -/
def ChartPermutations : Prop :=
  ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x : Key K}
    (p : B.Presentation x) (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2)),
    FromChart Y x p P → ∃ Q : P.Permutations, Q.Normalized

/-- Descent on actual triples, with the ordered blocks already identified. -/
def ChartDescent : Prop :=
  ∀ {L U M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x y : Key K}
    (p : B.Presentation x) (q : B.Presentation y) (s : B.Presentation x),
    q.residual = p.residual → s.residual = y →
    ∀ (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2))
      (I : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L U (t+1))
      (O : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} U M 1),
      FromChart Y x p P → FromChart Y y q I → FromChart Y x s O →
      (∀ j, I.block j = P.block j.castSucc) → O.block 0 = P.block (Fin.last (t+1)) →
      Nonempty (StageMaps P I O)

end PacketCoordinates
open PacketCoordinates

/-- Supply the factorization of charts from realizations of the middle keys,
residual co-temperedness and the two operator comparisons. -/
def ChartCutsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {R : D.Operators} {G : Index (Quadratic W)} {A : PacketCoordinates B} (Y : A.Charts R G),
    MiddleKeys B G →
    (∀ (x : Key K), InRange G x → ∀ p : B.Presentation x, p.residual.G.CoTempered p.residual.ψ) →
    ChartPermutations Y → ChartDescent Y → Factors Y

end Langlands.Endoscopy.CoTempered
