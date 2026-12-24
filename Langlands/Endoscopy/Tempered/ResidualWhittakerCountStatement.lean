import Langlands.Endoscopy.Tempered.PinnedCellStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open Whittaker InducedWhittaker

universe u v w i g r o a j t q f k

set_option maxHeartbeats 1200000 in
/-- In positive even orthogonal residual degree, count full Whittaker
functionals over the packet using connected multiplicity one. -/
def ResidualWhittakerCountStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k}),
    0 < P.p.residual.G.degree → P.B.C.kind (P.B.P P.p.residual).group = .evenO →
    S.ConnectedLines →
    (∀ b, FiniteDimensional ℂ (functionals S.N₀ S.ξ (residualPart P b))) ∧
    (∑ b : P.residualOcc, Module.finrank ℂ (functionals S.N₀ S.ξ (residualPart P b))) = 2

end Langlands.Endoscopy.Tempered
