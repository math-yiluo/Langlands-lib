import Langlands.Representation.NormalizedIntertwining.SegmentRunMergeGeneric
import Langlands.Representation.NormalizedIntertwining.SegmentRunMergeData
import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapInstance

/-!
# The merge move on the items invariant of arrangements

Two arrangements with the same members in source order (for instance an item `(i, lo, lo)`
followed by `(i, lo + 1, hi)`, and the merged item `(i, lo, hi)`) have the same flattened
source datum, and their block-diagonal reversals differ by the member permutation
`arrPerm A' * (arrPerm A)⁻¹`. The general merge move `mergeMove_generic` then carries the
items invariant of `A` to that of `A'`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Perm

theorem perm_mul_heq {a b : ℕ} (h : a = b) {σ τ : Equiv.Perm (Fin a)}
    {σ' τ' : Equiv.Perm (Fin b)} (hσ : HEq σ σ') (hτ : HEq τ τ') : HEq (σ * τ) (σ' * τ') := by
  subst h
  cases hσ
  cases hτ
  rfl

theorem exists_perm_heq {N : ℕ} {D D' : BlockShape N} (h : D = D')
    (τ : Equiv.Perm (Fin D'.length)) : ∃ ρ : Equiv.Perm (Fin D.length), HEq ρ τ := by
  subst h
  exact ⟨τ, HEq.rfl⟩

end Perm

section Instance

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
  {A A' : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A) (hA' : IsArrangement k A')
  (hsrc : (A.map itemSrcList).flatten = (A'.map itemSrcList).flatten)

local notation "𝕋" => F.canonicalTopologicalData

include hsrc in
/-- Arrangements with the same members in source order have the same flattened source shape. -/
theorem arr_source_shape_eq :
    (arrShape n hA').flatten (arrRefinement n hA') = (arrShape n hA).flatten (arrRefinement n hA) :=
  (srcShape_eq n hA' _ (srcPerm_spec n hA')).trans
    ((congrArg (permutedShape (segmentShape n k)) (srcPerm_eq n hA hA' hsrc).symm).trans
      (srcShape_eq n hA _ (srcPerm_spec n hA)).symm)

include hsrc in
/-- Arrangements with the same members in source order have the same flattened source blocks. -/
theorem arr_source_blocks_heq :
    HEq (Parabolic.flattenedSmoothFamily F 𝕋 (arrShape n hA') (arrRefinement n hA')
        (arrBlocks 𝕋 n k π hA'))
      (Parabolic.flattenedSmoothFamily F 𝕋 (arrShape n hA) (arrRefinement n hA)
        (arrBlocks 𝕋 n k π hA)) := by
  have hpb : HEq (permutedBlocks (B := segmentShape n k) (srcPerm n hA') (segmentBlocks 𝕋 k π))
      (permutedBlocks (B := segmentShape n k) (srcPerm n hA) (segmentBlocks 𝕋 k π)) := by
    rw [srcPerm_eq n hA hA' hsrc]
  exact (srcBlocks_heq.{uF, max uF uV} n hA' _ (srcPerm_spec n hA') 𝕋 π).trans
    (hpb.trans (srcBlocks_heq.{uF, max uF uV} n hA _ (srcPerm_spec n hA) 𝕋 π).symm)

include hsrc in
/-- Arrangements with the same members in source order have the same refined source
parameters. -/
theorem arr_source_param_heq :
    HEq (fun t : Fin m → ℂ => refinedParameter (arrShape n hA') (arrRefinement n hA')
        (arrSourceOffsets n k hA') (arrCentre k t))
      (fun t : Fin m → ℂ => refinedParameter (arrShape n hA) (arrRefinement n hA)
        (arrSourceOffsets n k hA) (arrCentre k t)) :=
  Function.hfunext rfl fun t t' h => by
    cases h
    have hpp : HEq (permutedParameter (B := segmentShape n k) (srcPerm n hA') (segmentParameter k t))
        (permutedParameter (B := segmentShape n k) (srcPerm n hA) (segmentParameter k t)) := by
      rw [srcPerm_eq n hA hA' hsrc]
    exact (srcParam_heq n hA' _ (srcPerm_spec n hA') t).trans
      (hpp.trans (srcParam_heq n hA _ (srcPerm_spec n hA) t).symm)

include hsrc in
/-- The reversal of `A'` is the reversal of `A` followed by the member permutation. -/
theorem arr_reversal_heq
    (ρ : Equiv.Perm (Fin ((arrShape n hA).flatten (arrRefinement n hA)).length))
    (hρ : HEq ρ (arrPerm n hA' * (arrPerm n hA)⁻¹)) :
    HEq (blockDiagonalPermutation (arrShape n hA') (arrRefinement n hA') (fun _ => Fin.revPerm))
      (ρ * blockDiagonalPermutation (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)) := by
  refine (blockDiagonalPermutation_arr_heq n hA').trans ?_
  have hg : arrPerm n hA' * (srcPerm n hA')⁻¹ =
      (arrPerm n hA' * (arrPerm n hA)⁻¹) * (arrPerm n hA * (srcPerm n hA)⁻¹) := by
    rw [← srcPerm_eq n hA hA' hsrc, mul_assoc, inv_mul_cancel_left]
  rw [hg]
  exact (perm_mul_heq (flatten_arrShape_length n hA) hρ (blockDiagonalPermutation_arr_heq n hA)).symm

/-- The target of the reversal of `A` is the datum `y_A (w₁ δ)`. -/
theorem arr_reversalTarget_shape :
    permutedShape ((arrShape n hA).flatten (arrRefinement n hA))
        (blockDiagonalPermutation (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)) =
      permutedShape (permutedShape (segmentShape n k) w₁) (arrY n hA w₁) :=
  (blockDiagonal_target_shape (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)).symm.trans
    (arrTarget_shape_eq_nested n k hA w₁ (arrY n hA w₁) (arrY_spec n hA w₁))

theorem arr_reversalTarget_blocks_heq :
    HEq (permutedBlocks
        (blockDiagonalPermutation (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (Parabolic.flattenedSmoothFamily F 𝕋 (arrShape n hA) (arrRefinement n hA)
          (arrBlocks 𝕋 n k π hA)))
      (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π))) :=
  (blockDiagonal_target_blocks_heq.{uF, max uF uV} 𝕋 (arrShape n hA) (arrRefinement n hA)
    (arrBlocks 𝕋 n k π hA) (fun _ => Fin.revPerm)).symm.trans
    (arrTarget_blocks_heq_nested.{uF, uV} 𝕋 n k π hA w₁ (arrY n hA w₁) (arrY_spec n hA w₁))

theorem arr_reversalTarget_param_heq :
    HEq (fun t : Fin m → ℂ => permutedParameter
        (blockDiagonalPermutation (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (refinedParameter (arrShape n hA) (arrRefinement n hA) (arrSourceOffsets n k hA)
          (arrCentre k t)))
      (fun t => permutedParameter (arrY n hA w₁)
        (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))) :=
  Function.hfunext rfl fun t t' h => by
    cases h
    exact (blockDiagonal_target_params_heq (arrShape n hA) (arrRefinement n hA)
      (fun _ => Fin.revPerm) (shiftedInner (arrShape n hA) (arrRefinement n hA)
        (arrSourceOffsets n k hA) (arrCentre k t))).symm.trans
      (heq_apply_of_heq (arrTarget_shape_eq_nested n k hA w₁ (arrY n hA w₁) (arrY_spec n hA w₁))
        (arrTarget_refinedParameter_heq n k hA w₁ (arrY n hA w₁) (arrY_spec n hA w₁)) t)

set_option maxHeartbeats 4000000 in
/-- The elements of the items invariant of `A` are the values of the reversal embedding, up to
casts. -/
theorem arrNested_reversalEmb_heq
    (y : Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length))
    (hzy : ∀ q, (segmentPosition k).symm
      (((show Equiv.Perm (Fin (segmentShape n k).length) from y) * w₁)⁻¹
        (Fin.cast (flatten_arrShape_length n hA) q)) = arrPosition n hA q)
    (t : Fin m → ℂ)
    (g : induced 𝕋 (arrShape n hA) (localImage 𝕋 (arrShape n hA) (arrRefinement n hA)
      (arrBlocks 𝕋 n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]))
      (arrCentre k t)) :
    HEq (inducedCast 𝕋 (arrTarget_shape_eq_nested n k hA w₁ y hzy)
        (arrTarget_blocks_heq_nested.{uF, uV} 𝕋 n k π hA w₁ y hzy)
        (heq_apply_of_heq (arrTarget_shape_eq_nested n k hA w₁ y hzy)
          (arrTarget_refinedParameter_heq n k hA w₁ y hzy) t)
        (refinementSourceEquiv 𝕋 (arrShape n hA)
          (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
          (refinedBlocks 𝕋 (arrShape n hA)
            (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
            (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks 𝕋 n k π hA g))
            (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
              (arrSourceOffsets n k hA)))
          (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks 𝕋 n k π hA g))
          (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
            (arrSourceOffsets n k hA)) (arrCentre k t) (fun _ => Iso.refl _)
          (inducedBlockMap (B := arrShape n hA)
            (π := localImage 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
              (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]))
            (π' := refinedBlocks 𝕋 (arrShape n hA)
              (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
              (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks 𝕋 n k π hA g))
              (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
                (arrSourceOffsets n k hA)))
            (localImageIncl 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
              (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])) (arrCentre k t) g)))
      (reversalEmb.{uF, uV} 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]) (arrCentre k t) g) :=
  (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _).trans
    (reversalEmb_heq_apply.{uF, uV} 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
      (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]) (arrCentre k t) g).symm

include hsrc in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- The merge move between arrangements with the same members in source order, with the ranges
stated up to casts. -/
theorem segmentRunMerge_heq (hC : NormalizedCocycleStatement.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (t₀ : Fin m → ℂ)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (X : RationalFamily (permutedBlocks w₁ (segmentBlocks 𝕋 k π))
      (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
      (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))
      (fun t => permutedParameter (arrY n hA w₁)
        (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))))
    (hX : IsRestrictedPresentation
      (IsNormalizedPresentation F ψ ν (B := permutedShape (segmentShape n k) w₁) (arrY n hA w₁)
        (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
      (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)) X)
    (hXreg : X.IsRegularAt t₀)
    (hrange : ∀ t f, ∃ g, HEq (X.num t f)
      (reversalEmb.{uF, uV} 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]) (arrCentre k t) g))
    (hcover : ∀ g, ∃ f, HEq (X.value t₀ f)
      (reversalEmb.{uF, uV} 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]) (arrCentre k t₀) g))
    (YS : RationalFamily (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
      (permutedBlocks (swapTau n k w₁ hA hA')
        (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π))))
      (fun t => permutedParameter (arrY n hA w₁)
        (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)))
      (fun t => permutedParameter (swapTau n k w₁ hA hA') (permutedParameter (arrY n hA w₁)
        (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)))))
    (hYS : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (swapTau n k w₁ hA hA')
        (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π))))
      (fun t => permutedParameter (arrY n hA w₁)
        (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))) YS)
    (Z : RationalFamily (permutedBlocks w₁ (segmentBlocks 𝕋 k π))
      (permutedBlocks ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from
        swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
      (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))
      (fun t => permutedParameter ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length)
        from swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedParameter (B := segmentShape n k) w₁
          (segmentParameter k t))))
    (hZ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from
        swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
      (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)) Z)
    (hZreg : Z.IsRegularAt t₀) :
    (∀ t f, ∃ g, HEq (Z.num t f)
      (reversalEmb.{uF, uV} 𝕋 (arrShape n hA') (arrRefinement n hA') (arrBlocks 𝕋 n k π hA')
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA') (fun g => Qi A'[g]) (arrCentre k t) g)) ∧
    (∀ g, ∃ f, HEq (Z.value t₀ f)
      (reversalEmb.{uF, uV} 𝕋 (arrShape n hA') (arrRefinement n hA') (arrBlocks 𝕋 n k π hA')
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA') (fun g => Qi A'[g]) (arrCentre k t₀) g)) := by
  have hB := arr_reversalTarget_shape n k w₁ hA
  have hπB := arr_reversalTarget_blocks_heq.{uF, uV} n k π w₁ hA
  have hθf := arr_reversalTarget_param_heq n k w₁ hA
  have hexρ := exists_perm_heq hB (swapTau n k w₁ hA hA')
  have hBa := arr_source_shape_eq n k hA hA' hsrc
  have hπa := arr_source_blocks_heq.{uF, uV} n k π hA hA' hsrc
  have hθa := arr_source_param_heq n k hA hA' hsrc
  have hw := arr_reversal_heq n k hA hA' hsrc hexρ.choose (hexρ.choose_spec.trans HEq.rfl)
  have hexY := exists_restrictedPresentation_heq.{uF, uV} ψ ν hB.symm hπB.symm
    hexρ.choose_spec.symm hθf.symm YS hYS
  have hδ₁ : ∀ g j, letI := (𝕋).topology
      Representation.IsIrreducible (arrBlocks 𝕋 n k π hA g j).representation ∧
        (arrBlocks 𝕋 n k π hA g j).IsAdmissible := fun g j => hπ _
  have hδ₂ : ∀ g j, letI := (𝕋).topology
      Representation.IsIrreducible (arrBlocks 𝕋 n k π hA' g j).representation ∧
        (arrBlocks 𝕋 n k π hA' g j).IsAdmissible := fun g j => hπ _
  have hP₁ := exists_blockDiagonal_regular.{uF, uV} ψ ν (arrShape n hA) (arrRefinement n hA)
    (arrBlocks 𝕋 n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) hδ₁
    (fun g => Qi A[g]) (fun g => hQi A[g]) (fun g => hQv A[g]) (arrCentre k t₀)
  have hP₂ := exists_blockDiagonal_regular.{uF, uV} ψ ν (arrShape n hA') (arrRefinement n hA')
    (arrBlocks 𝕋 n k π hA') (fun _ => Fin.revPerm) (arrSourceOffsets n k hA') hδ₂
    (fun g => Qi A'[g]) (fun g => hQi A'[g]) (fun g => hQv A'[g]) (arrCentre k t₀)
  exact mergeMove_generic.{uF, uV} ψ ν hC (permutedBlocks w₁ (segmentBlocks 𝕋 k π))
    (fun i => hπ _) (arrY n hA w₁) (swapTau n k w₁ hA hA')
    (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))
    X hX Z hZ t₀ hXreg hZreg
    (arrRefinement n hA) (arrBlocks 𝕋 n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA)
    hδ₁ (fun g => Qi A[g]) (fun g => hQi A[g]) (fun g => hQv A[g])
    (arrCentre k) (arrCentreConst k) arrCentreCoeff (arrCentre_affine k)
    hP₁.choose hP₁.choose_spec.1 t₀ hP₁.choose_spec.2
    (arrRefinement n hA') (arrBlocks 𝕋 n k π hA') (fun _ => Fin.revPerm) (arrSourceOffsets n k hA')
    hδ₂ (fun g => Qi A'[g]) (fun g => hQi A'[g]) (fun g => hQv A'[g])
    (arrCentre k) (arrCentreConst k) arrCentreCoeff (arrCentre_affine k)
    hP₂.choose hP₂.choose_spec.1 t₀ hP₂.choose_spec.2
    hBa hπa hθa hexρ.choose hw hexY.choose hexY.choose_spec.1 hB hπB hθf hexρ.choose_spec
    hrange hcover

include hsrc in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- The move between arrangements with the same members in source order on the items
invariant. -/
theorem segmentRunInvariant_sameSource (hC : NormalizedCocycleStatement.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (t₀ : Fin m → ℂ)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (YS : RationalFamily (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
      (permutedBlocks (swapTau n k w₁ hA hA')
        (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π))))
      (fun t => permutedParameter (arrY n hA w₁)
        (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)))
      (fun t => permutedParameter (swapTau n k w₁ hA hA') (permutedParameter (arrY n hA w₁)
        (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)))))
    (hYS : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (swapTau n k w₁ hA hA')
        (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π))))
      (fun t => permutedParameter (arrY n hA w₁)
        (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))) YS)
    (Z : RationalFamily (permutedBlocks w₁ (segmentBlocks 𝕋 k π))
      (permutedBlocks ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from
        swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
      (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))
      (fun t => permutedParameter ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length)
        from swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedParameter (B := segmentShape n k) w₁
          (segmentParameter k t))))
    (hZ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from
        swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
      (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)) Z)
    (hZreg : Z.IsRegularAt t₀) :
    SegmentRunInvariantTransfer ψ ν n k π Qi w₁ hA hA' t₀ := by
  intro hinv
  have hXr := hinv.choose_spec.2.2.1
  have hXv := hinv.choose_spec.2.2.2
  have hmain := segmentRunMerge_heq ψ ν n k π Qi w₁ hA hA' hsrc hC hπ t₀ hQi hQv hinv.choose
    hinv.choose_spec.1 hinv.choose_spec.2.1
    (fun t f => ⟨(hXr t f).choose, (heq_of_eq (hXr t f).choose_spec).trans
      (arrNested_reversalEmb_heq.{uF, uV} n k π Qi w₁ hA (arrY n hA w₁) (arrY_spec n hA w₁) t
        (hXr t f).choose)⟩)
    (fun g => ⟨(hXv g).choose, (heq_of_eq (hXv g).choose_spec).trans
      (arrNested_reversalEmb_heq.{uF, uV} n k π Qi w₁ hA (arrY n hA w₁) (arrY_spec n hA w₁) t₀ g)⟩)
    YS hYS Z hZ hZreg
  have hmove := arrY_move n hA hA' w₁
  have hexZ := exists_restrictedPresentation_heq.{uF, uV} ψ ν rfl HEq.rfl
    (heq_of_eq hmove) HEq.rfl Z hZ
  have hnum (t : Fin m → ℂ) (f) := RationalFamily.heq_num (κ := Fin m) rfl
    (permutedShape_heq_of_heq rfl (heq_of_eq hmove)) HEq.rfl
    (permutedBlocks_heq_of_heq rfl HEq.rfl (heq_of_eq hmove)) HEq.rfl
    (permutedParameterFun_heq_of_heq rfl HEq.rfl (heq_of_eq hmove)) hexZ.choose_spec.2 t
    (x₁ := f) (x₂ := f) HEq.rfl
  have hval (f) := RationalFamily.heq_value (κ := Fin m) rfl
    (permutedShape_heq_of_heq rfl (heq_of_eq hmove)) HEq.rfl
    (permutedBlocks_heq_of_heq rfl HEq.rfl (heq_of_eq hmove)) HEq.rfl
    (permutedParameterFun_heq_of_heq rfl HEq.rfl (heq_of_eq hmove)) hexZ.choose_spec.2 t₀
    (x₁ := f) (x₂ := f) HEq.rfl
  refine ⟨hexZ.choose, hexZ.choose_spec.1, ?_, fun t f => ?_, fun g'' => ?_⟩
  · change hexZ.choose.denAt t₀ ≠ 0
    rw [← (hnum t₀ 0).1]
    exact hZreg
  · have hg := (hmain.1 t f).choose_spec
    refine ⟨(hmain.1 t f).choose, eq_of_heq ?_⟩
    exact (hnum t f).2.symm.trans (hg.trans
      (arrNested_reversalEmb_heq.{uF, uV} n k π Qi w₁ hA' (arrY n hA' w₁) (arrY_spec n hA' w₁) t
        (hmain.1 t f).choose).symm)
  · have hf := (hmain.2 g'').choose_spec
    refine ⟨(hmain.2 g'').choose, eq_of_heq ?_⟩
    exact (hval _).symm.trans (hf.trans
      (arrNested_reversalEmb_heq.{uF, uV} n k π Qi w₁ hA' (arrY n hA' w₁) (arrY_spec n hA' w₁) t₀
        g'').symm)

end Instance

end Langlands.NormalizedIntertwining
