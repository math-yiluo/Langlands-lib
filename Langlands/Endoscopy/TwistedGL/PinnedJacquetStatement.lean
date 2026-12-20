import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Endoscopy.TwistedGL.PinnedPullback
import Langlands.Endoscopy.TwistedGL.RightRectangleStatement

/-! # Pinned transport of Jacquet functionals on block inductions -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining Whittaker MeasureTheory
open GenericIntertwining.BlockModels

universe u v z

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

set_option maxHeartbeats 1500000 in
/-- Pinned pullback after inducing the block equivalences preserves the Jacquet
functionals for matching tensor functionals and the same scalar Haar measure. -/
def PinnedJacquetStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : Continuous c) {n : ℕ} (D : BlockShape n),
  let T := F.canonicalTopologicalData
  letI := T.secondCountableTopology
  ∀ [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    [MeasurableSpace (GeneralLinear n F.Carrier)] [BorelSpace (GeneralLinear n F.Carrier)]
    (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
    (π' π : Blocks.{u,v} T D) (e : BlockEquivalences T D π' π),
  let δ := thetaBlocks F c hc hcont D π
  let U := upperUnipotent n F.Carrier
  let χ := entrywiseCharacter ψ.complex n
  (∀ x, ψ (c x) = ψ x) →
  ∀ (ω' : Module.Dual ℂ (BlockTensor T D π')) (ωθ : Module.Dual ℂ (BlockTensor T D.reverse δ)),
    (∀ x, ωθ (thetaTensor F c hc hcont D π
      (PiTensorProduct.map (fun i => (e i).toLinearMap) x)) = ω' x) →
  ∀ (Ω' : ∀ s, functionals U χ ((standard F D).ind (leviAction F D π' s)))
    (Ωθ : ∀ s, functionals U χ ((standard F D.reverse).ind (leviAction F D.reverse δ s))),
    JacquetFamily F D π' ψ μ ω' Ω' → JacquetFamily F D.reverse δ ψ μ ωθ Ωθ →
  ∀ (t : Fin D.length → ℂ) (P : PinnedPullback F c hc hcont D π t) (f : induced T D π' t),
    (Ωθ (thetaParameter t)).val (source F D.reverse δ (thetaParameter t)
      (P.equiv.toLinearEquiv (induceBlocks T D π' π e t f))) =
    (Ω' t).val (source F D π' t f)

end Langlands.Endoscopy.TwistedGL
