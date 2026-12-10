import Langlands.Representation.NormalizedIntertwining.PresentationHEq
import Langlands.Representation.NormalizedIntertwining.SegmentRunSwap

/-!
# The embedding of an arrangement into a permuted segment datum

For an arrangement `A` of the segment members and a permutation `z` of the segment positions
that puts the member of every position of the flattened arrangement there, the induced
representation of the item images embeds into `I(z δ, z λ(t))`, where `δ`, `λ(t)` are the
blocks and exponents of the segment datum: `localImageEmbedding` of the arrangement at the item
centres, followed by the cast along the equality of the two data.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Position

variable {m : ℕ} (n : Fin m → ℕ) {k : Fin m → ℕ} {A : List (Fin m × ℕ × ℕ)}
  (hA : IsArrangement k A)

/-- The permutation of the segment positions that puts at every position of the flattened
arrangement the member of the arrangement there. -/
def arrPerm : Equiv.Perm (Fin (∑ i, (k i + 1))) :=
  ((finCongr (flatten_arrShape_length n hA)).symm.trans
    ((arrPosition n hA).trans (segmentPosition k))).symm

theorem arrPerm_spec (q : Fin ((arrShape n hA).flatten (arrRefinement n hA)).length) :
    (segmentPosition k).symm ((arrPerm n hA)⁻¹ (Fin.cast (flatten_arrShape_length n hA) q)) =
      arrPosition n hA q := by
  change (segmentPosition k).symm ((segmentPosition k) (arrPosition n hA
    ((finCongr (flatten_arrShape_length n hA)).symm
      (Fin.cast (flatten_arrShape_length n hA) q)))) = _
  rw [Equiv.symm_apply_apply]
  congr 1

end Position

section Embedding

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := T.topology;
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks T n π x)
    (permutedBlocks Fin.revPerm (itemBlocks T n π x)) id (permutedParameter Fin.revPerm))
  {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A)
  (z : Equiv.Perm (Fin (∑ i, (k i + 1))))
  (hz : ∀ q, (segmentPosition k).symm (z⁻¹ (Fin.cast (flatten_arrShape_length n hA) q)) =
    arrPosition n hA q)

include hz in
theorem arrTarget_shape_eq :
    (arrShape n hA).flatten (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA)
      (fun _ => Fin.revPerm)) = permutedShape (segmentShape n k) z :=
  (congrArg ((arrShape n hA).flatten) (arrTargetRefinement_eq n hA)).trans
    (permutedShape_segment_eq_arr n hA z hz)

include hz in
theorem arrTarget_blocks_heq :
    HEq (Parabolic.flattenedSmoothFamily F T (arrShape n hA)
        (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks T n k π hA g)))
      (permutedBlocks z (segmentBlocks T k π)) :=
  (arrTarget_flattened_heq n hA T π).trans (flattened_arrBlocks_heq T n k π hA z hz)

include hz in
theorem arrTarget_param_heq (t : Fin m → ℂ) :
    HEq (flatParameter (arrShape n hA)
        (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (shiftedInner (arrShape n hA)
          (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
          (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
            (arrSourceOffsets n k hA)) (arrCentre k t)))
      (permutedParameter (B := segmentShape n k) z (segmentParameter k t)) :=
  (arrTarget_flatParameter_heq n hA (arrCentre k t)).trans (flat_arrParameter_heq n k hA z hz t)

/-- The embedding of the item images of `A` into `I(z δ, z λ(t))`. -/
def arrEmbedding (t : Fin m → ℂ) :
    InducedMap T (arrShape n hA)
      (localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]))
      (arrCentre k t) (B' := permutedShape (segmentShape n k) z)
      (permutedBlocks z (segmentBlocks T k π))
      (permutedParameter (B := segmentShape n k) z (segmentParameter k t)) :=
  letI := T.topology
  (inducedCast.{uF, max uF uV} T (arrTarget_shape_eq n k hA z hz)
      (arrTarget_blocks_heq.{uF, uV} T n k π hA z hz)
      (arrTarget_param_heq n k hA z hz t)).toIntertwiningMap.comp
    (localImageEmbedding.{uF, uV} T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
      (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]) (arrCentre k t))

theorem arrEmbedding_injective (t : Fin m → ℂ) :
    Function.Injective (arrEmbedding.{uF, uV} T n k π Qi hA z hz t) :=
  letI := T.topology
  (inducedCast.{uF, max uF uV} T (arrTarget_shape_eq n k hA z hz)
      (arrTarget_blocks_heq.{uF, uV} T n k π hA z hz)
      (arrTarget_param_heq n k hA z hz t)).injective.comp
    (localImageEmbedding_injective.{uF, uV} T (arrShape n hA) (arrRefinement n hA)
      (arrBlocks T n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA)
      (fun g => Qi A[g]) (arrCentre k t))

/-- The fixed compact-chart map realizing `arrEmbedding` at every parameter. -/
def arrChart :
    CompactChart T (arrShape n hA)
        (localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
          (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])) →ₗ[ℂ]
      CompactChart T (permutedShape (segmentShape n k) z) (permutedBlocks z (segmentBlocks T k π)) :=
  (mapCompactChart (blockTensorCast.{uF, max uF uV} T (arrTarget_shape_eq n k hA z hz)
      (arrTarget_blocks_heq.{uF, uV} T n k π hA z hz)).toLinearMap).comp
    (localImageChart.{uF, uV} T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
      (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]))

set_option maxHeartbeats 1000000 in
theorem compactRestriction_arrEmbedding (t : Fin m → ℂ)
    (x : induced T (arrShape n hA)
      (localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])) (arrCentre k t)) :
    compactRestriction (arrEmbedding.{uF, uV} T n k π Qi hA z hz t x) =
      arrChart.{uF, uV} T n k π Qi hA z hz (compactRestriction x) := by
  let := T.topology
  have h := compactRestriction_localImageEmbedding.{uF, uV} T (arrShape n hA) (arrRefinement n hA)
    (arrBlocks T n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])
    (arrCentre k t) x
  funext q
  change inducedEval (inducedCast.{uF, max uF uV} T (arrTarget_shape_eq n k hA z hz)
      (arrTarget_blocks_heq.{uF, uV} T n k π hA z hz) (arrTarget_param_heq n k hA z hz t)
      (localImageEmbedding.{uF, uV} T (arrShape n hA) (arrRefinement n hA)
        (arrBlocks T n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA)
        (fun g => Qi A[g]) (arrCentre k t) x)) q = _
  rw [inducedCast_eval]
  exact congrArg (blockTensorCast.{uF, max uF uV} T (arrTarget_shape_eq n k hA z hz)
    (arrTarget_blocks_heq.{uF, uV} T n k π hA z hz)) (congrFun h q)

section NestedEmbedding

variable (w₁ : Equiv.Perm (Fin (segmentShape n k).length))
  (y : Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length))
  (hzy : ∀ q, (segmentPosition k).symm
    (((show Equiv.Perm (Fin (segmentShape n k).length) from y) * w₁)⁻¹
      (Fin.cast (flatten_arrShape_length n hA) q)) = arrPosition n hA q)

include hzy in
theorem arrTarget_shape_eq_nested :
    (arrShape n hA).flatten (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA)
      (fun _ => Fin.revPerm)) = permutedShape (permutedShape (segmentShape n k) w₁) y :=
  (arrTarget_shape_eq n k hA _ hzy).trans (permutedShape_permutedShape (segmentShape n k) w₁ y).symm

include hzy in
theorem arrTarget_blocks_heq_nested :
    HEq (Parabolic.flattenedSmoothFamily F T (arrShape n hA)
        (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks T n k π hA g)))
      (permutedBlocks y (permutedBlocks w₁ (segmentBlocks T k π))) :=
  (arrTarget_blocks_heq.{uF, uV} T n k π hA _ hzy).trans
    (permutedBlocks_permutedBlocks (segmentShape n k) w₁ y (segmentBlocks T k π)).symm

include hzy in
theorem arrTarget_refinedParameter_heq :
    HEq (fun t : Fin m → ℂ => refinedParameter (arrShape n hA)
        (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
          (arrSourceOffsets n k hA)) (arrCentre k t))
      (fun t : Fin m → ℂ => permutedParameter y
        (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))) :=
  Function.hfunext rfl fun t t' h => by
    cases h
    exact (arrTarget_param_heq n k hA _ hzy t).trans
      (permutedParameter_permutedParameter (segmentShape n k) w₁ y (segmentParameter k t)).symm

/-- The embedding of the item images of `A` into `I(y (w₁ δ), y (w₁ λ(t)))`. -/
def arrNestedEmbedding (t : Fin m → ℂ) :
    InducedMap T (arrShape n hA)
      (localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]))
      (arrCentre k t) (B' := permutedShape (permutedShape (segmentShape n k) w₁) y)
      (permutedBlocks y (permutedBlocks w₁ (segmentBlocks T k π)))
      (permutedParameter y (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))) :=
  letI := T.topology
  (inducedCast.{uF, max uF uV} T (permutedShape_permutedShape (segmentShape n k) w₁ y).symm
      (permutedBlocks_permutedBlocks (segmentShape n k) w₁ y (segmentBlocks T k π)).symm
      (permutedParameter_permutedParameter (segmentShape n k) w₁ y
        (segmentParameter k t)).symm).toIntertwiningMap.comp
    (arrEmbedding.{uF, uV} T n k π Qi hA _ hzy t)

theorem arrNestedEmbedding_injective (t : Fin m → ℂ) :
    Function.Injective (arrNestedEmbedding.{uF, uV} T n k π Qi hA w₁ y hzy t) :=
  letI := T.topology
  (inducedCast.{uF, max uF uV} T (permutedShape_permutedShape (segmentShape n k) w₁ y).symm
      (permutedBlocks_permutedBlocks (segmentShape n k) w₁ y (segmentBlocks T k π)).symm
      (permutedParameter_permutedParameter (segmentShape n k) w₁ y
        (segmentParameter k t)).symm).injective.comp
    (arrEmbedding_injective.{uF, uV} T n k π Qi hA _ hzy t)

/-- The fixed compact-chart map realizing `arrNestedEmbedding`. -/
def arrNestedChart :
    CompactChart T (arrShape n hA)
        (localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
          (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])) →ₗ[ℂ]
      CompactChart T (permutedShape (permutedShape (segmentShape n k) w₁) y)
        (permutedBlocks y (permutedBlocks w₁ (segmentBlocks T k π))) :=
  (mapCompactChart (blockTensorCast.{uF, max uF uV} T
      (permutedShape_permutedShape (segmentShape n k) w₁ y).symm
      (permutedBlocks_permutedBlocks (segmentShape n k) w₁ y
        (segmentBlocks T k π)).symm).toLinearMap).comp
    (arrChart.{uF, uV} T n k π Qi hA _ hzy)

theorem compactRestriction_arrNestedEmbedding (t : Fin m → ℂ)
    (x : induced T (arrShape n hA)
      (localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])) (arrCentre k t)) :
    compactRestriction (arrNestedEmbedding.{uF, uV} T n k π Qi hA w₁ y hzy t x) =
      arrNestedChart.{uF, uV} T n k π Qi hA w₁ y hzy (compactRestriction x) := by
  let := T.topology
  have h := compactRestriction_arrEmbedding.{uF, uV} T n k π Qi hA _ hzy t x
  funext q
  change inducedEval (inducedCast.{uF, max uF uV} T
      (permutedShape_permutedShape (segmentShape n k) w₁ y).symm
      (permutedBlocks_permutedBlocks (segmentShape n k) w₁ y (segmentBlocks T k π)).symm
      (permutedParameter_permutedParameter (segmentShape n k) w₁ y (segmentParameter k t)).symm
      (arrEmbedding.{uF, uV} T n k π Qi hA _ hzy t x)) q = _
  rw [inducedCast_eval]
  exact congrArg (blockTensorCast.{uF, max uF uV} T
    (permutedShape_permutedShape (segmentShape n k) w₁ y).symm
    (permutedBlocks_permutedBlocks (segmentShape n k) w₁ y (segmentBlocks T k π)).symm)
    (congrFun h q)

end NestedEmbedding

end Embedding

end Langlands.NormalizedIntertwining

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF' uV'

section Invariant

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF'} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology;
    ∀ i, SmoothRep.{0, uF', max uF' uV'} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks F.canonicalTopologicalData n π x)
    (permutedBlocks Fin.revPerm (itemBlocks F.canonicalTopologicalData n π x)) id
    (permutedParameter Fin.revPerm))
  {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A)
  (w₁ : Equiv.Perm (Fin (segmentShape n k).length))

/-- The items invariant at `t₀` for the arrangement `A` and the permutation `y` of the datum
`w₁ (δ, λ(t))`: a restricted normalized presentation of `N(y, ·)`, regular at `t₀`, whose
numerators take values in the image of the arrangement embedding and whose value at `t₀`
covers that image. -/
def SegmentRunInvariant (t₀ : Fin m → ℂ)
    (y : Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length))
    (hzy : ∀ q, (segmentPosition k).symm
      (((show Equiv.Perm (Fin (segmentShape n k).length) from y) * w₁)⁻¹
        (Fin.cast (flatten_arrShape_length n hA) q)) = arrPosition n hA q) : Prop :=
  ∃ X : RationalFamily (permutedBlocks w₁ (segmentBlocks F.canonicalTopologicalData k π))
      (permutedBlocks y (permutedBlocks w₁ (segmentBlocks F.canonicalTopologicalData k π)))
      (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))
      (fun t => permutedParameter y
        (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))),
    IsRestrictedPresentation
      (IsNormalizedPresentation F ψ ν (B := permutedShape (segmentShape n k) w₁) y
        (permutedBlocks w₁ (segmentBlocks F.canonicalTopologicalData k π)))
      (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)) X ∧
    X.IsRegularAt t₀ ∧
    (∀ t f, ∃ g, X.num t f =
      inducedCast F.canonicalTopologicalData (arrTarget_shape_eq_nested n k hA w₁ y hzy)
        (arrTarget_blocks_heq_nested.{uF', uV'} F.canonicalTopologicalData n k π hA w₁ y hzy)
        (heq_apply_of_heq (arrTarget_shape_eq_nested n k hA w₁ y hzy)
          (arrTarget_refinedParameter_heq n k hA w₁ y hzy) t)
        (refinementSourceEquiv F.canonicalTopologicalData (arrShape n hA)
          (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
          (refinedBlocks F.canonicalTopologicalData (arrShape n hA)
            (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
            (fun g => permutedBlocks ((fun _ => Fin.revPerm) g)
              (arrBlocks F.canonicalTopologicalData n k π hA g))
            (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
              (arrSourceOffsets n k hA)))
          (fun g => permutedBlocks ((fun _ => Fin.revPerm) g)
            (arrBlocks F.canonicalTopologicalData n k π hA g))
          (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
            (arrSourceOffsets n k hA)) (arrCentre k t) (fun _ => Iso.refl _)
          (inducedBlockMap (B := arrShape n hA)
            (π := localImage F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
              (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
              (arrSourceOffsets n k hA) (fun g => Qi A[g]))
            (π' := refinedBlocks F.canonicalTopologicalData (arrShape n hA)
              (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
              (fun g => permutedBlocks ((fun _ => Fin.revPerm) g)
                (arrBlocks F.canonicalTopologicalData n k π hA g))
              (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
                (arrSourceOffsets n k hA)))
            (localImageIncl F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
              (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
              (arrSourceOffsets n k hA) (fun g => Qi A[g])) (arrCentre k t) g))) ∧
    (∀ g, ∃ f, X.value t₀ f =
      inducedCast F.canonicalTopologicalData (arrTarget_shape_eq_nested n k hA w₁ y hzy)
        (arrTarget_blocks_heq_nested.{uF', uV'} F.canonicalTopologicalData n k π hA w₁ y hzy)
        (heq_apply_of_heq (arrTarget_shape_eq_nested n k hA w₁ y hzy)
          (arrTarget_refinedParameter_heq n k hA w₁ y hzy) t₀)
        (refinementSourceEquiv F.canonicalTopologicalData (arrShape n hA)
          (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
          (refinedBlocks F.canonicalTopologicalData (arrShape n hA)
            (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
            (fun g => permutedBlocks ((fun _ => Fin.revPerm) g)
              (arrBlocks F.canonicalTopologicalData n k π hA g))
            (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
              (arrSourceOffsets n k hA)))
          (fun g => permutedBlocks ((fun _ => Fin.revPerm) g)
            (arrBlocks F.canonicalTopologicalData n k π hA g))
          (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
            (arrSourceOffsets n k hA)) (arrCentre k t₀) (fun _ => Iso.refl _)
          (inducedBlockMap (B := arrShape n hA)
            (π := localImage F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
              (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
              (arrSourceOffsets n k hA) (fun g => Qi A[g]))
            (π' := refinedBlocks F.canonicalTopologicalData (arrShape n hA)
              (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
              (fun g => permutedBlocks ((fun _ => Fin.revPerm) g)
                (arrBlocks F.canonicalTopologicalData n k π hA g))
              (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
                (arrSourceOffsets n k hA)))
            (localImageIncl F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
              (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
              (arrSourceOffsets n k hA) (fun g => Qi A[g])) (arrCentre k t₀) g)))

end Invariant

end Langlands.NormalizedIntertwining
