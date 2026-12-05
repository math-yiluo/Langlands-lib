import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Unitary.Basic

/-!
# Adjoints of normalized intertwining operators

Mœglin–Waldspurger (1989), §I.1 (4), p. 607: for unitarizable blocks, pair `I(π, -s̄)` with
`I(π, s)` by integrating over `K = GL_N(O_F)` the invariant Hermitian form of
`π_1 ⊗ ⋯ ⊗ π_m`. For these pairings the adjoint of `N(σ, π, s)` is
`N(σ⁻¹, σπ, -σs̄)`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory

universe uF uV

/-- MW §I.1 (4). Let `h_i` be invariant positive definite Hermitian forms on the blocks
`π_i`, `H` the form on `⊗_i π_{σ⁻¹ i}` with `H(⊗ v_i, ⊗ w_i) = ∏_i h_{σ⁻¹ i}(v_i, w_i)`,
and `μ` a Haar measure on `K`. If `A = N(σ, π, s)` and `A' = N(σ⁻¹, σπ, -σs̄)`, then for
`f ∈ I(π, s)` and `g ∈ I(σπ, -σs̄)`,
`∫_K H(g(k), (A f)(k)) dk = ∫_K H((A' g)(k), f(k)) dk`, the values of `A' g` and of `f`
being read in `⊗_i π_{σ⁻¹ i}` through the reindexings of the tensor factors. -/
def AdjointStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) →
    ∀ (h : ∀ i, letI := F.canonicalTopologicalData.topology
        InvariantPositiveForm (π i).representation)
      (σ : Equiv.Perm (Fin B.length))
      (H : BlockTensor F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π) →ₗ⋆[ℂ]
        BlockTensor F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π) →ₗ[ℂ] ℂ),
      (∀ v w : ∀ i, (permutedBlocks σ π i : Type (max uF uV)),
        H (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
          ∏ i, (h (σ⁻¹ i)).inner (v i) (w i)) →
      letI := F.canonicalTopologicalData.topology
      letI := F.canonicalTopologicalData.generalLinearTopologicalGroup N
      letI : MeasurableSpace (maximalCompact F.canonicalTopologicalData N) := borel _
      ∀ (μ : Measure (maximalCompact F.canonicalTopologicalData N)), μ.IsHaarMeasure →
      ∀ (s : Fin B.length → ℂ) A A',
        IsNormalizedValue F ψ ν σ π s A →
        IsNormalizedValue F ψ ν (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)
          (permutedParameter σ fun i => -star (s i)) A' →
        ∀ f g,
          ∫ k, H (inducedEval g (k : GeneralLinear N F.Carrier))
              (inducedEval (A f) (k : GeneralLinear N F.Carrier)) ∂μ =
            ∫ k, H ((PiTensorProduct.reindex ℂ (fun i => (permutedBlocks σ π i : Type (max uF uV)))
                  (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length))).symm (inducedEval (A' g) (k : GeneralLinear N F.Carrier)))
              (PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) σ
                (inducedEval f (k : GeneralLinear N F.Carrier))) ∂μ

end Langlands.NormalizedIntertwining
