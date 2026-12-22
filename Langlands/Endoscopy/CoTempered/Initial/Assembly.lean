import Langlands.Endoscopy.CoTempered.Initial.Bases
import Langlands.Endoscopy.CoTempered.Initial.SameTable

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure
open scoped Classical

universe u g r i o w t v k a l h f
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
  (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)

variable (H : InitialTableInputs.{u,g,r,i,o,w,t,v,k,a,l,h,f} c P T D)

local notation "F₀" => c.X.D.factors
local notation "G₀" => weilSubgroup c.X.D.factors.F c.X.D.factors.E

theorem initialAssemblyCheck (hA : ArthurBlocksStatement.{u})
    (hsh : StarShapeStatement.{u,g,r,i,o,w,t,v,k}) (hd : DirectSumLStatement.{u})
    (hpresent : B.Presents c.pres.residual) (hp : T.Previous)
    (hstd : ∀ (ρ : ∀ b, LRep nonarchimedean G₀ (c.X.dim b)),
      (∀ b (d : SL₂), (ρ b).val (1,d) = 1) →
      (∀ j w, Matrix.trace ((ρ (c.blocks.label j)).val (w,1)).val =
        Matrix.trace ((c.blocks.block j).φ.val (w,1)).val) →
      InitialFamilyShape (F₀).F (F₀).E (F₀).φπ₀ ρ
      (standardTwists (T.system.param (H.res (H.A (T.spectrum.code D.occ))))
        (H.seg (H.A (T.spectrum.code D.occ)))))
    (hT : TensorBlocksStatement.{u}) (hB : BlockGammaStatement.{u,u})
    (hs : WeilSpectrumStatement.{u,u}) (hL : BlockLambdaStatement.{u})
    (h : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Nonempty (InitialSameTable c P T D H)) :
    c.X.Almost P → c.X.D.Equation := by
  intro hπ
  obtain ⟨U⟩ := initialBasesExist c
  obtain ⟨F,⟨Y⟩⟩ := tableFactorsOfShape c P T D H U hA
    (basesArthurShape c hsh hd hpresent U) hp hπ (hstd U.ρ U.second (initialBasesTrace c U))
  exact checkPacket c P hT hB hs hL F Y (checkSameTable c P T D H hp h) hπ

end Langlands.Endoscopy.CoTempered
