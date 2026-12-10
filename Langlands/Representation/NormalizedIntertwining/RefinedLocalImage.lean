import Langlands.Representation.NormalizedIntertwining.BlockDiagonalRefinement
import Langlands.Representation.NormalizedIntertwining.RefinementCompactChart
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalTransport

/-!
# Images of the inner values on refined data

Let `B` be a block shape refined by `S`, with blocks `δ g` of the inner shapes, permutations
`σ g`, real offsets `v g` and rational families `Q g` of `N(σ g, δ g, ·)`. The image `J g` of the
inner value `refinedLocalValue Q g` (at the real offsets) is a block of `B`. The induced
representation of these images embeds into the induced representation of the permuted inner
blocks through `refinementSourceEquiv`, and the value of the normalized operator of the
block-diagonal permutation factors through this embedding (`blockDiagonal_value_localImage`).
Everything is stated for a general refinement, so that applications only instantiate it.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Image

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

section Block

variable {n : ℕ} (D : BlockShape n) (ρ : Blocks.{uF, uV} T D) (σ : Equiv.Perm (Fin D.length))
  (u : Fin D.length → ℝ) (Q : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ))

/-- The value of a rational family of `N(σ, ρ, ·)` at the real exponents `u`, on the products
induced from them. -/
def blockLocalValue :
    letI := T.topology
    (T.twistedProductInduced D ρ u).representation.IntertwiningMap
      (T.twistedProductInduced (permutedShape D σ) (permutedBlocks σ ρ)
        (fun i => u (σ⁻¹ i))).representation :=
  letI := T.topology
  (yEquiv T (permutedShape D σ) (permutedBlocks σ ρ) (fun i => u (σ⁻¹ i))).symm.toIntertwiningMap.comp
    ((Q.value (fun j => (u j : ℂ))).comp (yEquiv T D ρ u).toIntertwiningMap)

theorem isSmooth_blockLocalValue_range :
    letI := T.topology
    IsSmooth (blockLocalValue T D ρ σ u Q).range.toRepresentation := by
  let := T.topology
  intro x
  obtain ⟨K, hK⟩ := (T.twistedProductInduced (permutedShape D σ) (permutedBlocks σ ρ)
    (fun i => u (σ⁻¹ i))).isSmooth (x : _)
  exact ⟨K, fun h => Subtype.ext (hK h)⟩

/-- The image of the value at the real exponents. -/
def blockImage : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier) :=
  letI := T.topology
  SmoothRep.of (blockLocalValue T D ρ σ u Q).range.toRepresentation
    (isSmooth_blockLocalValue_range T D ρ σ u Q)

/-- The inclusion of the image. -/
def blockImageIncl :
    letI := T.topology
    (blockImage T D ρ σ u Q).representation.IntertwiningMap
      (T.twistedProductInduced (permutedShape D σ) (permutedBlocks σ ρ)
        (fun i => u (σ⁻¹ i))).representation :=
  letI := T.topology
  { toLinearMap := (blockLocalValue T D ρ σ u Q).range.toSubmodule.subtype
    isIntertwining' := fun _ => rfl }

theorem blockImageIncl_injective : Function.Injective (blockImageIncl T D ρ σ u Q) :=
  Subtype.val_injective

/-- The value onto its image. -/
def blockImageQuot :
    letI := T.topology
    (T.twistedProductInduced D ρ u).representation.IntertwiningMap
      (blockImage T D ρ σ u Q).representation :=
  letI := T.topology
  { toLinearMap := (blockLocalValue T D ρ σ u Q).toLinearMap.rangeRestrict
    isIntertwining' := by
      intro h
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact Representation.IntertwiningMap.isIntertwining _ _ (blockLocalValue T D ρ σ u Q) h x }

theorem blockImageQuot_surjective : Function.Surjective (blockImageQuot T D ρ σ u Q) :=
  LinearMap.surjective_rangeRestrict _

theorem blockImageIncl_comp_blockImageQuot :
    (blockImageIncl T D ρ σ u Q).comp (blockImageQuot T D ρ σ u Q) =
      blockLocalValue T D ρ σ u Q := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  rfl

end Block

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ)
  (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))

theorem refinedLocalValue_eq_block (g : Fin B.length) :
    refinedLocalValue T B S δ σ v Q g = blockLocalValue T (S g) (δ g) (σ g) (v g) (Q g) :=
  rfl

/-- The image of every inner value at the real offsets, as a block of `B`. -/
def localImage : Blocks.{uF, max uF uV} T B :=
  fun g => blockImage T (S g) (δ g) (σ g) (v g) (Q g)

/-- The inclusion of the image of an inner value. -/
def localImageIncl (g : Fin B.length) :
    letI := T.topology
    (localImage T B S δ σ v Q g).representation.IntertwiningMap
      (refinedBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) g).representation :=
  blockImageIncl T (S g) (δ g) (σ g) (v g) (Q g)

theorem localImageIncl_injective (g : Fin B.length) :
    Function.Injective (localImageIncl T B S δ σ v Q g) :=
  blockImageIncl_injective T (S g) (δ g) (σ g) (v g) (Q g)

/-- An inner value onto its image. -/
def localImageQuot (g : Fin B.length) :
    letI := T.topology
    (refinedBlocks T B S δ v g).representation.IntertwiningMap
      (localImage T B S δ σ v Q g).representation :=
  blockImageQuot T (S g) (δ g) (σ g) (v g) (Q g)

theorem localImageQuot_surjective (g : Fin B.length) :
    Function.Surjective (localImageQuot T B S δ σ v Q g) :=
  blockImageQuot_surjective T (S g) (δ g) (σ g) (v g) (Q g)

theorem localImageIncl_comp_localImageQuot (g : Fin B.length) :
    (localImageIncl T B S δ σ v Q g).comp (localImageQuot T B S δ σ v Q g) =
      refinedLocalValue T B S δ σ v Q g :=
  blockImageIncl_comp_blockImageQuot T (S g) (δ g) (σ g) (v g) (Q g)

end Image

section Embedding

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

theorem inducedBlockMap_comp {N : ℕ} {B : BlockShape N} {π₁ π₂ π₃ : Blocks.{uF, uV} T B}
    (d : ∀ i, letI := T.topology; (π₁ i).representation.IntertwiningMap (π₂ i).representation)
    (e : ∀ i, letI := T.topology; (π₂ i).representation.IntertwiningMap (π₃ i).representation)
    (s : Fin B.length → ℂ) (f : induced T B π₁ s) :
    inducedBlockMap (fun i => (e i).comp (d i)) s f = inducedBlockMap e s (inducedBlockMap d s f) := by
  apply induced_ext
  intro g
  rw [inducedEval_inducedBlockMap, inducedEval_inducedBlockMap, inducedEval_inducedBlockMap,
    ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  rfl

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} T (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ)
  (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))

/-- The embedding of the induced representation of the images of the inner values into the
induced representation of the permuted inner blocks, at the outer parameter `μ`. -/
abbrev localImageEmbedding (μ : Fin B.length → ℂ) :
    InducedMap T B (localImage T B S δ σ v Q) μ
      (B' := B.flatten (blockDiagonalRefinement B S σ))
      (Parabolic.flattenedSmoothFamily F T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)))
      (flatParameter B (blockDiagonalRefinement B S σ)
        (shiftedInner B (blockDiagonalRefinement B S σ) (permutedOffsets B S σ v) μ)) :=
  letI := T.topology
  (refinementSourceEquiv T B (blockDiagonalRefinement B S σ)
      (refinedBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
      (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) μ
      (fun _ => Iso.refl _)).toIntertwiningMap.comp
    (inducedBlockMap (B := B) (π := localImage T B S δ σ v Q)
      (π' := refinedBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
      (fun g => localImageIncl T B S δ σ v Q g) μ)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
theorem localImageEmbedding_injective (μ : Fin B.length → ℂ) :
    Function.Injective (localImageEmbedding T B S δ σ v Q μ) := by
  let := T.topology
  have h1 := (refinementSourceEquiv T B (blockDiagonalRefinement B S σ)
      (refinedBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
      (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) μ
      (fun _ => Iso.refl _)).injective
  have h2 := inducedBlockMap_injective (B := B) (π := localImage T B S δ σ v Q)
      (π' := refinedBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
      (fun g => localImageIncl T B S δ σ v Q g)
      (fun g => localImageIncl_injective T B S δ σ v Q g) μ
  exact h1.comp h2

/-- The inner values onto their images, induced at the outer parameter `μ`. -/
abbrev localImageQuotMap (μ : Fin B.length → ℂ) :
    InducedMap T B (refinedBlocks T B S δ v) μ (localImage T B S δ σ v Q) μ :=
  inducedBlockMap (B := B) (π := refinedBlocks T B S δ v) (π' := localImage T B S δ σ v Q)
    (fun g => localImageQuot T B S δ σ v Q g) μ

theorem localImageQuotMap_surjective (μ : Fin B.length → ℂ) :
    Function.Surjective (localImageQuotMap T B S δ σ v Q μ) :=
  inducedBlockMap_surjective (B := B) (π := refinedBlocks T B S δ v)
    (π' := localImage T B S δ σ v Q) (fun g => localImageQuot T B S δ σ v Q g)
    (fun g => localImageQuot_surjective T B S δ σ v Q g) μ

/-- The fixed linear map of compact charts that realizes `localImageEmbedding` at every outer
parameter. -/
def localImageChart :
    CompactChart T B (localImage T B S δ σ v Q) →ₗ[ℂ]
      CompactChart T (B.flatten (blockDiagonalRefinement B S σ))
        (Parabolic.flattenedSmoothFamily F T B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g))) :=
  (mapCompactChart (refinementCoefficientEval.{uF, max uF uV} T B (blockDiagonalRefinement B S σ)
      (refinedBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
      (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v)
      (fun _ => Iso.refl _))).comp
    (compactBlockMap (fun g => localImageIncl T B S δ σ v Q g))

set_option maxHeartbeats 1000000 in
theorem compactRestriction_localImageEmbedding (μ : Fin B.length → ℂ)
    (x : induced T B (localImage T B S δ σ v Q) μ) :
    compactRestriction (localImageEmbedding.{uF, uV} T B S δ σ v Q μ x) =
      localImageChart.{uF, uV} T B S δ σ v Q (compactRestriction x) :=
  compactRestriction_refinementSourceEquiv.{uF, max uF uV} T B (blockDiagonalRefinement B S σ)
    (refinedBlocks T B (blockDiagonalRefinement B S σ)
      (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
    (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) (fun _ => Iso.refl _) μ
    (inducedBlockMap (B := B) (π := localImage T B S δ σ v Q)
      (π' := refinedBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
      (fun g => localImageIncl T B S δ σ v Q g) μ x)

/-- The induced inclusions after the induced quotient maps are the induced inner values. -/
theorem inducedBlockMap_localImage (μ : Fin B.length → ℂ)
    (f : induced T B (refinedBlocks T B S δ v) μ) :
    inducedBlockMap (B := B) (π := localImage T B S δ σ v Q)
        (π' := refinedBlocks T B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
        (fun g => localImageIncl T B S δ σ v Q g) μ
        (inducedBlockMap (B := B) (π := refinedBlocks T B S δ v)
          (π' := localImage T B S δ σ v Q) (fun g => localImageQuot T B S δ σ v Q g) μ f) =
      inducedBlockMap (B := B) (π := refinedBlocks T B S δ v)
        (π' := refinedBlocks T B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
        (fun g => refinedLocalValue T B S δ σ v Q g) μ f := by
  have h := inducedBlockMap_comp T (B := B) (π₁ := refinedBlocks T B S δ v)
    (π₂ := localImage T B S δ σ v Q)
    (π₃ := refinedBlocks T B (blockDiagonalRefinement B S σ)
      (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
    (fun g => localImageQuot T B S δ σ v Q g) (fun g => localImageIncl T B S δ σ v Q g) μ f
  have hc : (fun g => (localImageIncl T B S δ σ v Q g).comp (localImageQuot T B S δ σ v Q g)) =
      fun g => refinedLocalValue T B S δ σ v Q g :=
    funext fun g => localImageIncl_comp_localImageQuot T B S δ σ v Q g
  rw [hc] at h
  exact h.symm

end Embedding

section Transport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {N : ℕ}

theorem inducedCast_eq_of_heq {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ : Blocks.{uF, uV} T D} (hρ : HEq ρ τ)
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ} (hst : HEq s t)
    {f : induced T B ρ s} {f' : induced T D τ t} (hf : HEq f f') :
    inducedCast T h hρ hst f = f' := by
  subst D
  have hρ' := eq_of_heq hρ
  subst τ
  have hst' := eq_of_heq hst
  subst t
  exact eq_of_heq hf

/-- The embeddings of equal refined data agree. -/
theorem localImageEmbedding_heq
    {B B' : BlockShape N} {S : BlockRefinement B} {S' : BlockRefinement B'}
    {δ : ∀ g, Blocks.{uF, max uF uV} T (S g)} {δ' : ∀ g, Blocks.{uF, max uF uV} T (S' g)}
    {σ : ∀ g, Equiv.Perm (Fin (S g).length)} {σ' : ∀ g, Equiv.Perm (Fin (S' g).length)}
    {v : ∀ g, Fin (S g).length → ℝ} {v' : ∀ g, Fin (S' g).length → ℝ}
    {Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g))}
    {Q' : ∀ g, RationalFamily (δ' g) (permutedBlocks (σ' g) (δ' g)) id (permutedParameter (σ' g))}
    {μ : Fin B.length → ℂ} {μ' : Fin B'.length → ℂ}
    (hB : B = B') (hS : HEq S S') (hδ : HEq δ δ') (hσ : HEq σ σ') (hv : HEq v v')
    (hQ : HEq Q Q') (hμ : HEq μ μ')
    {x : induced T B (localImage T B S δ σ v Q) μ}
    {x' : induced T B' (localImage T B' S' δ' σ' v' Q') μ'} (hx : HEq x x') :
    HEq (localImageEmbedding.{uF, uV} T B S δ σ v Q μ x)
      (localImageEmbedding.{uF, uV} T B' S' δ' σ' v' Q' μ' x') := by
  subst hB
  cases hS
  cases hδ
  cases hσ
  cases hv
  cases hQ
  cases hμ
  cases hx
  rfl

end Transport

section Normalized

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- The value of the normalized operator of a block-diagonal permutation on the image of the
refinement equivalence factors through the embedding of the induced images of the inner
values. -/
theorem blockDiagonal_value_localImage
    (hδ : ∀ g j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible)
    (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (hQ : ∀ g, IsNormalizedPresentation F ψ ν (σ g) (δ g) (Q g))
    (hQv : ∀ g, (Q g).IsRegularAt (fun j => (v g j : ℂ)))
    (P : RationalFamily (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (permutedBlocks (blockDiagonalPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ))
      id (permutedParameter (blockDiagonalPermutation B S σ)))
    (hP : IsNormalizedPresentation F ψ ν (blockDiagonalPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ) P)
    (t : Fin B.length → ℂ) (hPt : P.IsRegularAt (flatParameter B S (shiftedInner B S v t)))
    (f : induced F.canonicalTopologicalData B (refinedBlocks F.canonicalTopologicalData B S δ v) t) :
    P.value (flatParameter B S (shiftedInner B S v t))
        (refinementSourceEquiv F.canonicalTopologicalData B S
          (refinedBlocks F.canonicalTopologicalData B S δ v) δ v t (fun _ => Iso.refl _) f) =
      blockDiagonalTargetCast F.canonicalTopologicalData B S δ σ (shiftedInner B S v t)
        (refinementSourceEquiv F.canonicalTopologicalData B (blockDiagonalRefinement B S σ)
          (refinedBlocks F.canonicalTopologicalData B (blockDiagonalRefinement B S σ)
            (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
          (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) t (fun _ => Iso.refl _)
          (inducedBlockMap (T := F.canonicalTopologicalData) (B := B) (π := localImage F.canonicalTopologicalData B S δ σ v Q)
            (π' := refinedBlocks F.canonicalTopologicalData B (blockDiagonalRefinement B S σ)
              (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
            (fun g => localImageIncl F.canonicalTopologicalData B S δ σ v Q g) t
            (inducedBlockMap (T := F.canonicalTopologicalData) (B := B)
              (π := refinedBlocks F.canonicalTopologicalData B S δ v)
              (π' := localImage F.canonicalTopologicalData B S δ σ v Q)
              (fun g => localImageQuot F.canonicalTopologicalData B S δ σ v Q g) t f))) := by
  rw [inducedBlockMap_localImage.{uF, uV} F.canonicalTopologicalData B S δ σ v Q t f]
  exact blockDiagonal_value_refinedSource.{uF, uV} ψ ν B S δ σ v hδ Q hQ hQv P hP t hPt f

end Normalized

end Langlands.NormalizedIntertwining
