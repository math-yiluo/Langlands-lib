import Langlands.Endoscopy.ECR.Split

/-! # Standard dimensions in a proper classical endoscopic split -/

namespace Langlands.Endoscopy.Generic
open ECR Packet

universe u v w i

/-- Triviality of the Arthur factor at every summand, with the Weil part
under the boundedness convention of `ECR.Catalog`. -/
def TemperedBlocks {C : Catalog.{u,v,w}} (P : Parameter.{u,v,w,i} C) : Prop :=
  ∀ b ∈ P.blocks, C.arthurDim b = 1

/-- Twisting by a conjugate-self-dual character leaves the standard and
Arthur dimensions of each summand unchanged. -/
def TwistDimensions (C : Catalog.{u,v,w}) : Prop :=
  ∀ (η : C.U →* ℂˣ), C.character η → (∀ z, η (C.conjugate z) = (η z)⁻¹) →
    ∀ b, C.dim (C.twist η b) = C.dim b ∧ C.arthurDim (C.twist η b) = C.arthurDim b

/-- Descent at a nonidentity component. Both twisted parameters have strictly
smaller standard dimension. On the tempered locus all three Arthur elements
vanish and the two factors remain tempered. -/
def SplitDescentStatement : Prop :=
  ∀ {C : Catalog.{u,v,w}}, TwistDimensions C →
    ∀ (P : Parameter.{u,v,w,i} C) (s : A P.I), P.family.centralRelations.mkQ s ≠ 0 →
    ∀ D : P.Split s,
      C.dimension D.pos.param.blocks + C.dimension D.neg.param.blocks = C.dimension P.blocks ∧
      C.dimension D.pos.param.blocks < C.dimension P.blocks ∧
      C.dimension D.neg.param.blocks < C.dimension P.blocks ∧
      (TemperedBlocks P → TemperedBlocks D.pos.param ∧ TemperedBlocks D.neg.param ∧
        P.sArthur = 0 ∧ D.pos.param.sArthur = 0 ∧ D.neg.param.sArthur = 0)

end Langlands.Endoscopy.Generic
