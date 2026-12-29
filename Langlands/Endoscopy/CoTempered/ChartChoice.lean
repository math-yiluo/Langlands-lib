import Langlands.Endoscopy.CoTempered.ChartFactorization

/-! # A single choice of splitting in each induction chart -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind UntwistedGL
universe u v w i g r o a z v₁ v₂

namespace PacketCoordinates

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {x : Key K} {p : B.Presentation x}

/-- A presentation realized in a given packet chart. -/
abbrev Chart.Model (X : A.Chart R p) :=
  {P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} X.source.level X.target.level p.t //
    X.models P}

/-- Select one splitting wherever the chart has a model. No compatibility
of the induction with the packet is needed to make this choice. -/
abbrev Selection (Y : A.Charts R G) :=
  ∀ x hx p, Nonempty (Y x hx p).Model → (Y x hx p).Model

variable {Y : A.Charts R G} (C : Selection Y)

/-- The selected presentations, retaining their levels as indices. -/
inductive Chosen (x : Key K) (p : B.Presentation x) :
    ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ},
      Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t → Prop where
  | pick (hx : InRange G x) (h : Nonempty (Y x hx p).Model) : Chosen x p (C x hx p h).val

set_option maxHeartbeats 1600000 in
/-- Analytic comparisons tested on the selected models alone. -/
structure ChosenAnalysis : Prop where
  merge : ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x : Key K}
    (p : B.Presentation x) (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2)),
    Chosen C x p P →
    ∃ (J : P.Merged)
      (hc : IsClosed (J.shape.parabolic A.blocks.E : Set (GeneralLinear J.rank A.blocks.E)))
      (_ : LocallyCompactSpace M.G) (_ : NonarchimedeanGroup M.G)
      (_ : SecondCountableTopology M.G)
      (_ : LocallyCompactSpace L.G) (_ : NonarchimedeanGroup L.G)
      (_ : LocallyCompactSpace (GeneralLinear J.rank A.blocks.E))
      (_ : NonarchimedeanGroup (GeneralLinear J.rank A.blocks.E))
      (X : P.PermutationRealization J hc),
      ∀ σ, RowModel.{u,z,u,r} (X.op σ) J.shape (outsideFirst J σ.val)
  stage : ∀ {L U M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x y : Key K}
    (p : B.Presentation x) (q : B.Presentation y) (s : B.Presentation x),
    q.residual = p.residual → s.residual = y →
    ∀ (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2))
      (I : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L U (t+1))
      (O : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} U M 1),
      Chosen C x p P → Chosen C y q I → Chosen C x s O →
      (∀ j, I.block j = P.block j.castSucc) → O.block 0 = P.block (Fin.last (t+1)) →
      ∃ (_ : LocallyCompactSpace M.G) (_ : NonarchimedeanGroup M.G)
        (_ : T2Space M.G) (_ : SecondCountableTopology M.G)
        (_ : LocallyCompactSpace U.G) (_ : NonarchimedeanGroup U.G)
        (_ : LocallyCompactSpace (GeneralLinear (A.blocks.C.dim (O.block 0)) A.blocks.E))
        (_ : NonarchimedeanGroup (GeneralLinear (A.blocks.C.dim (O.block 0)) A.blocks.E)),
        Nonempty (StageRealization.{u,v,w,i,g,r,o,o,i,max g (r+1),v₁,v₂} P I O)

end PacketCoordinates
open PacketCoordinates

/-- Multiplicity-freeness on the intermediate packets makes the analytic
comparisons independent of the chosen splittings. -/
def ChartChoiceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    (Y : A.Charts R G) (C : Selection Y),
    (∀ x : Key K, InRange G x → (B.packet x).MultiplicityFree) →
    (ChosenAnalysis.{u,v,w,i,g,r,o,a,z,v₁,v₂} C ↔ ChartAnalysis.{u,v,w,i,g,r,o,a,z,v₁,v₂} Y)

end Langlands.Endoscopy.CoTempered
