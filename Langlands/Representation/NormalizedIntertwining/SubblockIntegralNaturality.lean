import Langlands.Representation.NormalizedIntertwining.InversionIntegralCoordinates
import Langlands.Representation.NormalizedIntertwining.SegmentInducedMaps
import Langlands.Representation.Shahidi.IntertwiningPadic

/-!
# Naturality of the standard intertwining integral in the blocks

Blockwise intertwining maps `a i : π_i → π'_i` induce maps `I(π, s) → I(π', s)`. Where the
standard intertwining integrals for `π` and `π'` both converge, they commute with these
induced maps: the integrand for `π'` at the image of `f` is the tensor product of the `a i`
applied to the integrand for `π` at `f`, and intertwiners preserve weak integrals.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N}

/-- Convergent standard intertwining integrals commute with blockwise induced maps. -/
theorem intertwiningIntegral_inducedBlockMap [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (σ : Equiv.Perm (Fin B.length)) {π π' : Blocks.{uF, uV} T B}
    (a : ∀ i, letI := T.topology; (π i).representation.IntertwiningMap (π' i).representation)
    (s : Fin B.length → ℂ)
    {A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)}
    {A' : InducedMap T B π' s (permutedBlocks σ π') (permutedParameter σ s)} :
    letI := T.topology
    ∀ [BorelSpace F.Carrier],
      IsIntertwiningIntegral μ σ π s A → IsIntertwiningIntegral μ σ π' s A' →
      ∀ f, A' (inducedBlockMap a s f) =
        inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
          (π' := permutedBlocks σ π') (fun i => a (σ⁻¹ i)) (permutedParameter σ s) (A f) := by
  let := T.topology
  intro _ hA hA' f
  let := T.leviTopology B
  let := T.leviTopologicalGroup B
  have hcA := (isIntertwiningIntegral_iff_coordinates T σ μ A).mp hA
  have hcA' := (isIntertwiningIntegral_iff_coordinates T σ μ A').mp hA'
  let m := FiniteTensor.externalMap (H := fun i => GeneralLinear (B.size i) F.Carrier) a
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change inducedEval (A' (inducedBlockMap a s f)) g =
    inducedEval (inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ π)
      (π' := permutedBlocks σ π') (fun i => a (σ⁻¹ i)) (permutedParameter σ s) (A f)) g
  have h₁ := (hcA f g).map m
  have h₂ := hcA' (inducedBlockMap a s f) g
  have hsm : IsSmooth (blockTensorRepresentation T B π') :=
    FiniteTensor.isSmooth_external _ (fun i => (π' i).property)
  have h := SmoothWeakIntegral.HasIntegral.unique (T.leviCompactOpenCofinal B) hsm h₂ h₁
  change _ = PiTensorProduct.map (fun i => (a (σ⁻¹ i)).toLinearMap) (inducedEval (A f) g)
  apply (PiTensorProduct.reindex ℂ (fun i => (π' i : Type uV)) σ).symm.injective
  refine h.trans ?_
  exact PiTensorProduct.map_reindex_symm (fun i => (a i).toLinearMap) σ _

end Langlands.NormalizedIntertwining
