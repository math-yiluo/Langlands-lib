import Langlands.Endoscopy.TwistedGL.MainDiagramStatement
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral
import Langlands.Representation.Whittaker.GelfandGraev

/-! # The inducing normalization and the tempered Whittaker equation -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining Whittaker

universe u v z

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (D : BlockShape n) (π' π : Blocks.{u,max u v} F.canonicalTopologicalData D)
    (w : Equiv.Perm (Fin D.length)) (e : BlockEquivalences F.canonicalTopologicalData D π' π)

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 1400000 in
/-- The composite on inducing tensors fixes a nonzero Whittaker functional.
The target transport only changes the indexing by equality. -/
def IsLeviNormalized : Prop :=
  letI := F.canonicalTopologicalData.topology
  let δ := thetaBlocks F c hc hcont D π
  ∃ (h : permutedShape D.reverse w = D) (hδ : HEq (permutedBlocks (B := D.reverse) w δ) π')
    (ω : functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
      (leviTensor 𝕋 D π 0).representation), ω ≠ 0 ∧
    ∀ x : BlockTensor 𝕋 D π,
      ω.val (PiTensorProduct.map (fun i => (e i).toLinearMap)
        (blockTensorCast 𝕋 h hδ (tensorReindex (B := D.reverse) δ w
          (thetaTensor F c hc hcont D π x)))) = ω.val x

/-- The tempered comparison at zero for this permutation and these inducing
maps. It concerns only the action on the full induction at zero. -/
def WhittakerAtZero : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∀ W, IsTwistedValue.{u,v,z} F c hc hcont ψ ν D π' π 0 w e W →
    ∃ Ω : functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n)
      (induced 𝕋 D π 0).representation, Ω ≠ 0 ∧ ∀ f, Ω.val (W f) = Ω.val f

end Langlands.Endoscopy.TwistedGL
