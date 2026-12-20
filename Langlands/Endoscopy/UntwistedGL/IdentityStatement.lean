import Langlands.Endoscopy.UntwistedGL.StringIdentityStatement
import Langlands.Endoscopy.UntwistedGL.ConsumerStatement

/-! # The untwisted GL identity in the standard parabolic model -/

noncomputable section

namespace Langlands.Endoscopy.UntwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining TwistedGL
open GenericIntertwining.BlockModels
open _root_.Langlands.Endoscopy.Classification (ParabolicModel)

universe u v

set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n)

local notation "𝕋" => F.canonicalTopologicalData

/-- The parabolic model on the standard product Levi with the normalized
induction character. -/
def blockModel : ParabolicModel (GeneralLinear n F.Carrier) (B.Levi F.Carrier) where
  P := B.parabolic F.Carrier
  closed := B.isClosed_parabolic F.Carrier
  project := B.leviProjection F.Carrier
  lift := B.leviInParabolic F.Carrier
  section_eq := B.leviProjection_section F.Carrier
  contProject := (B.leviProjectionContinuous F.Carrier).continuous
  contLift := (B.leviInParabolicContinuous F.Carrier).continuous
  half := B.inflateCharacter ((𝕋).leviHalfCharacter B)

variable (π' π : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (σ : Equiv.Perm (Fin B.length)) (e : BlockEquivalences F.canonicalTopologicalData B π' π)
    (s : Fin B.length → ℂ)

/-- Formulas for the two factors on the original inducing tensor.
Reindex the target value to read the normalized operator in permuted
block coordinates. The extension uses the same reindexing followed by
the tensor of the block maps. -/
def InBlockCoordinates {x : (blockModel F B).Lift}
    (op : ParabolicModel.Operator (leviTensor 𝕋 B π s).representation x) : Prop :=
  ∃ (h : permutedShape B σ = B) (hπ : HEq (permutedBlocks σ π) π'),
    let L := (tensorReindex π σ).trans (blockTensorCast 𝕋 h hπ)
    (∀ y, op.extension y = PiTensorProduct.map (fun i => (e i).toLinearMap) (L y)) ∧
    ∀ R : InducedMap 𝕋 B π s π' s, IsNormalizedTo.{u,v} F ψ ν σ R →
      ∀ (f : induced 𝕋 B π s) g, L ((op.normalized f).val.val g) = inducedEval (R f) g

/-- Realization of the two factors with the Tits representative and
the self-map identity for every operator with these formulas. -/
def BlockRealization : Prop :=
  ∀ (π' π : Blocks.{u,max u v} 𝕋 B) (σ : Equiv.Perm (Fin B.length))
    (e : BlockEquivalences 𝕋 B π' π) (s : Fin B.length → ℂ),
    BlockIdentity.{u,v} F ψ ν B π' π σ e s →
    ∃ x : (blockModel F B).Lift, x.rep = weylRepresentative B σ ∧
      (∃ op : ParabolicModel.Operator (leviTensor 𝕋 B π s).representation x,
        InBlockCoordinates.{u,v} F ψ ν B π' π σ e s op) ∧
      ∀ op : ParabolicModel.Operator (leviTensor 𝕋 B π s).representation x,
        InBlockCoordinates.{u,v} F ψ ν B π' π σ e s op →
        Compares.{u,v,u,max u v} op F ψ ν B π' π σ e s ∧ op.selfMap = 1

end

/-- The equal-exponent and co-tempered identities, with the identification
of the self-map on the standard GL section space. -/
def IdentityStatement : Prop :=
  EqualExponentStatement.{u,v} ∧ CoTemperedRowsStatement.{u,v} ∧
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}, 0 < n → ∀ B : BlockShape n,
    CommonShiftIdentity.{u,v} F ψ ν B ∧ StringIdentity.{u,v} F ψ ν B ∧
      BlockRealization.{u,v} F ψ ν B

end Langlands.Endoscopy.UntwistedGL
