import Langlands.Representation.NormalizedIntertwining.PresentationIntegralComparison

/-! # Naturality for maps between twisted inducing blocks -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory

universe uF uV uW

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {B : BlockShape N} {π : Blocks.{uF, uV} T B} {ξ : Blocks.{uF, uW} T B}
  {s t : Fin B.length → ℂ}

/-- Induce a map between families whose determinant twists have already been applied. -/
def inducedTwistedBlockMap
    (a : letI := T.topology; ∀ i, (twistedBlocks T B π s i).representation.IntertwiningMap
      (twistedBlocks T B ξ t i).representation) :
    letI := T.topology
    (induced T B π s).representation.IntertwiningMap (induced T B ξ t).representation :=
  letI := T.topology
  T.normalizedProductInducedMap B a

/-- Evaluation of the induced map applies the tensor product of its block maps. -/
theorem inducedEval_inducedTwistedBlockMap
    (a : letI := T.topology; ∀ i, (twistedBlocks T B π s i).representation.IntertwiningMap
      (twistedBlocks T B ξ t i).representation)
    (f : induced T B π s) (g : GeneralLinear N F.Carrier) :
    inducedEval (π := ξ) (s := t) (inducedTwistedBlockMap (π := π) (ξ := ξ) a f) g =
      PiTensorProduct.map (fun i => (a i).toLinearMap)
        (inducedEval (π := π) (s := s) f g) := rfl

set_option maxHeartbeats 600000 in
/-- Two convergent integrals for the same permutation commute with the maps
of their already twisted inducing factors. -/
theorem IsIntertwiningIntegral.congr_of_twistedBlockMaps
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (w : Equiv.Perm (Fin B.length))
    {A : InducedMap T B π s (permutedBlocks w π) (permutedParameter w s)}
    {D : InducedMap T B ξ t (permutedBlocks w ξ) (permutedParameter w t)}
    (a : letI := T.topology; ∀ i, (twistedBlocks T B π s i).representation.IntertwiningMap
      (twistedBlocks T B ξ t i).representation) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    IsIntertwiningIntegral («T» := T) (B := B) ν.measure w π s A →
    IsIntertwiningIntegral («T» := T) (B := B) ν.measure w ξ t D →
    ∀ f : induced T B π s,
      inducedTwistedBlockMap (B := permutedShape B w)
        (π := permutedBlocks w π) (ξ := permutedBlocks w ξ)
        (s := permutedParameter w s) (t := permutedParameter w t)
        (fun i => a (w⁻¹ i)) (A f) =
          D (inducedTwistedBlockMap (π := π) (ξ := ξ) (s := s) (t := t) a f) := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro hA hD
  let E := inducedTwistedBlockMap (π := π) (ξ := ξ) (s := s) (t := t) a
  let E' := inducedTwistedBlockMap (B := permutedShape B w)
    (π := permutedBlocks w π) (ξ := permutedBlocks w ξ)
    (s := permutedParameter w s) (t := permutedParameter w t) (fun i => a (w⁻¹ i))
  let c : BlockTensor T B π →ₗ[ℂ] BlockTensor T B ξ :=
    PiTensorProduct.map (fun i => (a i).toLinearMap)
  have hs := inducedEval_inducedTwistedBlockMap (π := π) (ξ := ξ) (s := s) (t := t) a
  have ht (f : induced T (permutedShape B w) (permutedBlocks w π) (permutedParameter w s))
      (g : GeneralLinear N F.Carrier) :=
    (PiTensorProduct.map_reindex_symm (fun i => (a i).toLinearMap) w
      (inducedEval (π := permutedBlocks w π) (s := permutedParameter w s) f g)).symm
  exact IsIntertwiningIntegral.congr_of_eval (T := T) (B := B) (C := B) (σ := w) (τ := w)
    ν hA hD rfl E.toLinearMap E'.toLinearMap c hs ht

end Langlands.NormalizedIntertwining
