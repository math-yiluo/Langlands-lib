import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentSwapSlice
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison

/-! # Transport of a permutation intertwiner along rank and shape equalities -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric MeasureTheory

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- Shape transport of a permutation amounts to casting its input and output labels. -/
theorem castBlockPermutation_apply {n : ℕ} {S Q : BlockShape n} (h : S = Q)
    (σ : Equiv.Perm (Fin S.length)) (a : Fin Q.length) :
    (h ▸ σ : Equiv.Perm (Fin Q.length)) a =
      Fin.cast (congrArg BlockShape.length h)
        (σ (Fin.cast (congrArg BlockShape.length h.symm) a)) := by
  cases h
  rfl

/-- Shape transport of a parameter function casts its input labels. -/
theorem castBlockParameter_apply {n : ℕ} {S Q : BlockShape n} (h : S = Q)
    (z : Fin S.length → ℂ) (a : Fin Q.length) :
    (h ▸ z : Fin Q.length → ℂ) a = z (Fin.cast (congrArg BlockShape.length h.symm) a) := by
  cases h
  rfl

/-- Transport a presentation along equalities of rank, shape, inducing blocks and
permutation. On the compact chart the source coefficients use the transport
of block tensors, and the target coefficients use that same transport
conjugated by the two tensor reindexings. -/
theorem exists_unnormalizedPresentation_rankShape [MeasurableSpace F.Carrier]
    {m n : ℕ} {S : BlockShape m} {Q : BlockShape n}
    (h : m = n) (hS : S = Q.rankCast h.symm)
    {π : Blocks.{uF, uV} T S} {ρ : Blocks.{uF, uV} T Q}
    (hρ : (hS ▸ π : Blocks T (Q.rankCast h.symm)) = ρ)
    {σ : Equiv.Perm (Fin S.length)} {τ : Equiv.Perm (Fin Q.length)}
    (hτ : (hS ▸ σ : Equiv.Perm (Fin (Q.rankCast h.symm).length)) = τ)
    (μ : Measure F.Carrier)
    (P : RationalFamily ρ (permutedBlocks τ ρ) id (permutedParameter τ))
    (hP : IsUnnormalizedPresentation μ τ ρ P) :
    ∃ P' : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsUnnormalizedPresentation μ σ π P' ∧
      ∀ (z : Fin S.length → ℂ) (w : Fin Q.length → ℂ),
        (hS ▸ z : Fin (Q.rankCast h.symm).length → ℂ) = w →
        (P'.IsRegularAt z ↔ P.IsRegularAt w) ∧
        ∀ (f : induced T S π z) (f' : induced T Q ρ w),
          (∀ k : maximalCompact T n, blockTensorRankShapeEquiv Q h hS hρ
            (compactRestriction f (maximalCompactRankCast h.symm k)) =
              compactRestriction f' k) →
          ∀ k : maximalCompact T n, tensorReindex ρ τ
            (blockTensorRankShapeEquiv Q h hS hρ
              ((tensorReindex π σ).symm
                (compactRestriction (P'.value z f) (maximalCompactRankCast h.symm k)))) =
            compactRestriction (P.value w f') k := by
  subst m
  subst S
  subst ρ
  subst τ
  refine ⟨P, hP, ?_⟩
  intro z w hw
  change z = w at hw
  subst w
  refine ⟨Iff.rfl, ?_⟩
  intro f f' hf k
  have he : f = f' := compactRestriction_injective z (funext hf)
  subst f'
  exact (tensorReindex π σ).apply_symm_apply _

end Langlands.NormalizedIntertwining
