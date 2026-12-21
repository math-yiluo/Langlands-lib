import Langlands.Endoscopy.CoTempered.MiddleParameters
import Langlands.Endoscopy.CoTempered.PermutationDescent
import Langlands.Endoscopy.Classification.LocalBlockTwist
import Langlands.Endoscopy.UntwistedGL.ConsumerStatement

/-! # Analytic realizations of packet charts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind UntwistedGL

universe u v w i g r o a z v₁ v₂ s

namespace PacketCoordinates

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}

set_option maxHeartbeats 1600000 in
/-- Models on the parabolics that occur in a cut. The merged operators
are compared on the actual section spaces, with the permutation read in
the order of the merged parabolic. -/
structure ChartAnalysis (Y : A.Charts R G) : Prop where
  merge : ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x : Key K}
    (p : B.Presentation x) (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2)),
    FromChart Y x p P →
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
      FromChart Y x p P → FromChart Y y q I → FromChart Y x s O →
      (∀ j, I.block j = P.block j.castSucc) → O.block 0 = P.block (Fin.last (t+1)) →
      ∃ (_ : LocallyCompactSpace M.G) (_ : NonarchimedeanGroup M.G)
        (_ : T2Space M.G) (_ : SecondCountableTopology M.G)
        (_ : LocallyCompactSpace U.G) (_ : NonarchimedeanGroup U.G)
        (_ : LocallyCompactSpace (GeneralLinear (A.blocks.C.dim (O.block 0)) A.blocks.E))
        (_ : NonarchimedeanGroup (GeneralLinear (A.blocks.C.dim (O.block 0)) A.blocks.E)),
        Nonempty (StageRealization.{u,v,w,i,g,r,o,o,i,max g (r+1),v₁,v₂} P I O)

end PacketCoordinates
open PacketCoordinates

/-- Analytic models of the cuts suffice for the factorization used in
the maximal reduction. Every residual row is itself co-tempered. -/
def ChartFactorizationStatement : Prop :=
  EqualExponentStatement.{u,z} → CoTemperedRowsStatement.{u,z} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {R : D.Operators} {G : Index (Quadratic W)} {A : PacketCoordinates B}
    {V : Type s} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (_M : B.BlockModels ρ),
    (∀ x, B.Presents x) → CatalogConditions B → ∀ (Y : A.Charts R G),
    ChartAnalysis.{u,v,w,i,g,r,o,a,z,v₁,v₂} Y →
    (∀ (x : Key K), InRange G x → ∀ p : B.Presentation x, p.residual.G.CoTempered p.residual.ψ) ∧
      Factors Y

end Langlands.Endoscopy.CoTempered
