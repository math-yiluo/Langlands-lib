import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapInstance

/-!
# The swap move on the items invariant

The move of `segmentRunInvariant_move` along the transposition of two adjacent items of different
segments, with the holomorphy point of the refined swap supplied by
`exists_holomorphic_refinedSwap`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Swap

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology;
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks F.canonicalTopologicalData n π x)
    (permutedBlocks Fin.revPerm (itemBlocks F.canonicalTopologicalData n π x)) id
    (permutedParameter Fin.revPerm))
  (w₁ : Equiv.Perm (Fin (segmentShape n k).length))
  (L R : List (Fin m × ℕ × ℕ)) (x x' : Fin m × ℕ × ℕ)
  (hA : IsArrangement k (L ++ x :: x' :: R)) (hA' : IsArrangement k (L ++ x' :: x :: R))

set_option maxHeartbeats 4000000 in
/-- The swap move on the items invariant. -/
theorem segmentRunInvariant_swap (hC : NormalizedCocycleStatement.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation)
    (hne : x.1 ≠ x'.1) (t₀ : Fin m → ℂ)
    (hPair : HasRefinedPairPolynomials.{uF, uV} F ψ ν (arrShape n hA)
      (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
      (localImage F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
        (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA) (fun g => Qi (L ++ x :: x' :: R)[g]))
      (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks F.canonicalTopologicalData n k π hA g))
      (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA)))
    (Q : RationalFamily (localImage F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
        (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA) (fun g => Qi (L ++ x :: x' :: R)[g])) (permutedBlocks (B := arrShape n hA) (swapPerm L R x x') (localImage F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
        (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA) (fun g => Qi (L ++ x :: x' :: R)[g]))) id
      (permutedParameter (B := arrShape n hA) (swapPerm L R x x')))
    (hQ : IsNormalizedPresentation F ψ ν (B := arrShape n hA) (swapPerm L R x x') (localImage F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
        (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA) (fun g => Qi (L ++ x :: x' :: R)[g])) Q)
    (hQreg : Q.IsRegularAt (arrCentre k t₀)) (hQs : Function.Surjective (Q.value (arrCentre k t₀)))
    (Z : RationalFamily (permutedBlocks w₁ (segmentBlocks F.canonicalTopologicalData k π)) (permutedBlocks ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks F.canonicalTopologicalData k π))) (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))
      (fun t => permutedParameter ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedParameter (B := segmentShape n k) w₁
        (segmentParameter k t))))
    (hZ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks F.canonicalTopologicalData k π))) (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)) Z)
    (hZreg : Z.IsRegularAt t₀) :
    SegmentRunInvariantTransfer ψ ν n k π Qi w₁ hA hA' t₀ :=
  have hhol := exists_holomorphic_refinedSwap.{uF, uV} ψ ν n k π L R x x' hA hπ hne
  segmentRunInvariant_move ψ ν n k π Qi w₁ hA hA' (swapPerm L R x x') (swap_length L R x x')
    (swap_get L R x x') hC hπ t₀ hhol.choose_spec.choose hhol.choose_spec.choose_spec.1
    hhol.choose hhol.choose_spec.choose_spec.2 hPair Q hQ hQreg hQs Z hZ hZreg

end Swap

end Langlands.NormalizedIntertwining
