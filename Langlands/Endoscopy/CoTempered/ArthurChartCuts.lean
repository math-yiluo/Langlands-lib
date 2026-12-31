import Langlands.Endoscopy.CoTempered.ChartTransport
import Langlands.Endoscopy.CoTempered.ArthurStage

/-! # Packet charts with fixed regular Weyl models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
universe u v w i g r o a d f l

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace PacketCoordinates

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G}

/-- The same regular realizations are used in every cut containing a given parabolic. -/
abbrev ChartLines (R : D.Operators) (G : Index (Quadratic W)) :=
  ∀ x, InRange G x → ∀ p : B.Presentation x, ArthurLines.{u,v,w,i,g,r,o,a,d,f,l} R p

variable (C : Selection Y) (Z : ChartLines.{u,v,w,i,g,r,o,a,d,f,l} R G)

/-- The Arthur model obtained by evaluating the prescribed lines at a selected
splitting. The presentation and its model are both indices. -/
inductive ChosenModel (x : Key K) (p : B.Presentation x) :
    ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ}
      (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t), P.ArthurModels → Prop where
  | pick (hx : InRange G x) (h : Nonempty (Y x hx p).Model) (T : Action R p)
      (N : p.Counts) (S : R.Splitting p N) (real : R.Realizes p N)
      (eq : (C x hx p h).val = ((Y x hx p).lift T).stage N (Y x hx p).blocks S) :
      ChosenModel x p _ ((Z x hx p).models T ((Y x hx p).lift T) N (Y x hx p).blocks S)

/-- Geometric comparisons on cuts of selected packet models, using only the
fixed regular realizations for these parabolics. -/
def ChosenGeometry : Prop :=
  ∀ {L U M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x y : Key K}
    (p : B.Presentation x) (q : B.Presentation y) (s : B.Presentation x),
    q.residual = p.residual → s.residual = y →
    ∀ (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2))
      (I : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L U (t+1))
      (O : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} U M 1)
      (J : P.ArthurModels) (H : I.ArthurModels) (F : O.ArthurModels),
      ChosenModel C Z x p P J → ChosenModel C Z y q I H → ChosenModel C Z x s O F →
      (∀ j, I.block j = P.block j.castSucc) → O.block 0 = P.block (Fin.last (t+1)) →
      letI := J.loc
      letI := J.nonarch
      letI := H.loc
      letI := H.nonarch
      ∃ (_ : SecondCountableTopology M.G)
        (_ : LocallyCompactSpace (GeneralLinear (A.blocks.C.dim (O.block 0)) A.blocks.E))
        (_ : NonarchimedeanGroup (GeneralLinear (A.blocks.C.dim (O.block 0)) A.blocks.E)),
        Nonempty (Presentation.ArthurStage J H F)

end PacketCoordinates
open PacketCoordinates

/-- For the fixed regular models it suffices to check geometry on selected cuts.
The resulting factorization works with every splitting of every chart. -/
def ArthurChartCutsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G} (C : Selection Y) (Z : ChartLines.{u,v,w,i,g,r,o,a,d,f,l} R G),
    MiddleKeys B G →
    (∀ (x : Key K), InRange G x → ∀ p : B.Presentation x, p.residual.G.CoTempered p.residual.ψ) →
    (∀ x : Key K, InRange G x → (B.packet x).MultiplicityFree) →
    ChosenPermutations C → ChosenGeometry C Z → Factors Y

end Langlands.Endoscopy.CoTempered
