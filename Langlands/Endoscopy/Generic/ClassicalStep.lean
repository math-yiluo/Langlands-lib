import Langlands.Endoscopy.Generic.ClassicalPacket

/-! # The nonsingleton step for a connected classical group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Packet ECR ECR.Parabolic
universe u v w i g r o j b h z e a m p k l

/-- The regular character test for a connected component, with a proper
split and genericity of both smaller packets at all normalizations. -/
def ClassicalStepStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)
    (w' : WhittakerDatum F X.G),
    TwistDimensions C → TemperedBlocks P → 1 < Fintype.card X.Q.I →
    (∀ s : A P.I, ConnectedSign P s → P.family.centralRelations.mkQ s ≠ 0 →
      ∃ D : ClassicalPacket.Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s,
        Nonempty (ClassicalPacket.Comparison.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l} X w' D) ∧
        (∀ n, TensorRelation (X.full w') D.datum n) ∧
        (C.dimension D.split.pos.param.blocks < C.dimension P.blocks →
          TemperedBlocks D.split.pos.param → ∀ wp, D.pos.GenericAt wp) ∧
        (C.dimension D.split.neg.param.blocks < C.dimension P.blocks →
          TemperedBlocks D.split.neg.param → ∀ wn, D.neg.GenericAt wn)) →
    X.GenericAt w'

end Langlands.Endoscopy.Generic
