import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapFamilies
import Langlands.Representation.NormalizedIntertwining.SegmentRunHeads
import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapCase
import Langlands.Representation.NormalizedIntertwining.SegmentRunHolomorphy

/-!
# The exchange move for unlinked items

The items invariant passes across the exchange of two adjacent items of different segments
that are not linked in the Speh segment datum: the exchange operator of the item images comes
from `exists_swapQ` and the pair denominators from `arr_hasRefinedPairPolynomials`.
For the arrangement `A = L ++ x :: y :: R`, `exists_segLine_restricted` supplies `Z`, a
presentation of the composite `N(swapTau · arrY A, w₁ δ, ·)` of the original datum restricted
along `t ↦ w₁ λ(t)`, regular at `t₀` by hypothesis (a). The regular point of the refined member
exchange on the arrangement is obtained inside `segmentRunInvariant_swap` from
`exists_holomorphic_refinedSwap`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Discharge

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology;
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks F.canonicalTopologicalData n π x)
    (permutedBlocks Fin.revPerm (itemBlocks F.canonicalTopologicalData n π x)) id
    (permutedParameter Fin.revPerm))

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 2000000 in
/-- The exchange move of the items invariant for two adjacent unlinked items of different
segments. -/
theorem segmentRunSwap_of_unlinked (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hUnl : UnlinkedSpehPairStatement.{uF, uV}) (hL : LanglandsQuotientImageStatement.{uF, uV})
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (k : Fin m → ℕ) (t₀ : Fin m → ℂ)
    (Δ : Fin m → (𝕋).Segment.{max uF uV, uF}) (hΔ : ∀ i, (Δ i).degree = n i + 1)
    (ρ : letI := (𝕋).topology;
      ∀ i, SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := (Δ i).rank))
    (hρ : ∀ i, ((Δ i).twist ((((Δ i).length : ℝ) - 1) / 2)).base.IsRepresentedBy (ρ i))
    (hρu : ∀ i, letI := (𝕋).topology; IsUnitarizable (ρ i).obj.representation)
    (hhead : ∀ i, (𝕋).IsSegmentHead (Δ i) ((hΔ i).symm ▸ π i))
    (w₁ : Equiv.Perm (Fin (segmentShape n k).length))
    (ha : ∀ j₁ j₂ : Fin (permutedShape (segmentShape n k) w₁).length, j₁ < j₂ →
      -1 < (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) j₁ -
        permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) j₂).re)
    (L R : List (Fin m × ℕ × ℕ)) (x y : Fin m × ℕ × ℕ)
    (hnl : ¬ (spehSegmentData k t₀ Δ ρ).Linked x y) (hne : x.1 ≠ y.1)
    (hA : IsArrangement k (L ++ x :: y :: R)) (hA' : IsArrangement k (L ++ y :: x :: R)) :
    SegmentRunInvariantTransfer.{uF, uV} ψ ν n k π Qi w₁ hA hA' t₀ := by
  have hQ := exists_swapQ.{uF, uV} ψ ν n π Qi hcoc hUnl hL hπ hQi hQv k t₀ Δ hΔ ρ hρ hρu hhead
    L R x y hA hnl
  have hZ := exists_segLine_restricted.{uF, uV} n k ψ ν hcoc htemp π hπ w₁
    ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from
      swapTau n k w₁ hA hA') * arrY n hA w₁) t₀ ha
  have hPair := arr_hasRefinedPairPolynomials.{uF, uV} ψ ν n π Qi hL hπ hQi hQv Δ hΔ hhead k hA
  exact segmentRunInvariant_swap.{uF, uV} ψ ν n k π Qi w₁ L R x y hA hA' hcoc
    (fun i => ⟨(hπ i).1, (hπ i).2.1, (hπ i).2.2.2⟩) hne t₀ hPair
    hQ.choose hQ.choose_spec.1 hQ.choose_spec.2.1 hQ.choose_spec.2.2
    hZ.choose hZ.choose_spec.1 hZ.choose_spec.2

end Discharge

end Langlands.NormalizedIntertwining
