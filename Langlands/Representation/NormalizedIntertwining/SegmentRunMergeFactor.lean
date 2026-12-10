import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapGeneric
import Langlands.Representation.NormalizedIntertwining.RefinedLocalImage
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.SegmentCenterShift

/-!
# The numerator of a block-diagonal reversal along an affine parameter family

For a full normalized presentation `P` of a block-diagonal permutation, regular at one point of
the refined parameters `refinedParameter B S v (μ s)` of an affine family `μ`, the numerator at
every such point is the denominator times the embedding of the induced images of the inner
values after the induced quotient maps.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section CastChart

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {N : ℕ}

/-- The compact restriction of a cast section is the cast of its compact restriction. -/
theorem compactRestriction_inducedCast {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ : Blocks.{uF, uV} T D} (hρ : HEq ρ τ)
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ} (hst : HEq s t) (f : induced T B ρ s) :
    compactRestriction (inducedCast T h hρ hst f) =
      mapCompactChart (blockTensorCast T h hρ).toLinearMap (compactRestriction f) := by
  funext k
  exact inducedCast_eval T h hρ hst f k

end CastChart

section Maps

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} T (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ)
  (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))

/-- The inverse of the refinement equivalence followed by the induced quotient maps onto the
images of the inner values. -/
def reversalQuot (t : Fin B.length → ℂ) :
    InducedMap T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
      (refinedParameter B S v t) (localImage T B S δ σ v Q) t :=
  letI := T.topology
  (localImageQuotMap.{uF, uV} T B S δ σ v Q t).comp
    (refinementSourceEquiv T B S (refinedBlocks T B S δ v) δ v t
      (fun _ => Iso.refl _)).symm.toIntertwiningMap

/-- The embedding of the induced images of the inner values into the target of the
block-diagonal permutation. -/
def reversalEmb (t : Fin B.length → ℂ) :
    InducedMap T B (localImage T B S δ σ v Q) t
      (permutedBlocks (blockDiagonalPermutation B S σ) (Parabolic.flattenedSmoothFamily F T B S δ))
      (permutedParameter (blockDiagonalPermutation B S σ) (refinedParameter B S v t)) :=
  letI := T.topology
  (blockDiagonalTargetCast T B S δ σ (shiftedInner B S v t)).toIntertwiningMap.comp
    (localImageEmbedding.{uF, uV} T B S δ σ v Q t)

/-- The fixed compact-chart map of `reversalQuot`. -/
def reversalQuotChart :
    CompactChart T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) →ₗ[ℂ]
      CompactChart T B (localImage T B S δ σ v Q) :=
  (compactBlockMap (π := refinedBlocks T B S δ v) (π' := localImage T B S δ σ v Q)
    (fun g => localImageQuot T B S δ σ v Q g)).comp
    (inverseCompactChart (0 : Fin B.length → ℂ) (fun t =>
      refinementSourceEquiv T B S (refinedBlocks T B S δ v) δ v t (fun _ => Iso.refl _)))

/-- The fixed compact-chart map of `reversalEmb`. -/
def reversalEmbChart :
    CompactChart T B (localImage T B S δ σ v Q) →ₗ[ℂ]
      CompactChart T (permutedShape (B.flatten S) (blockDiagonalPermutation B S σ))
        (permutedBlocks (blockDiagonalPermutation B S σ) (Parabolic.flattenedSmoothFamily F T B S δ)) :=
  (mapCompactChart (blockTensorCast.{uF, max uF uV} T (blockDiagonal_target_shape B S σ)
      (blockDiagonal_target_blocks_heq.{uF, max uF uV} T B S δ σ)).toLinearMap).comp
    (localImageChart.{uF, uV} T B S δ σ v Q)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 4000000 in
theorem compactRestriction_reversalQuot (t : Fin B.length → ℂ)
    (x : induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
      (refinedParameter B S v t)) :
    compactRestriction (reversalQuot.{uF, uV} T B S δ σ v Q t x) =
      reversalQuotChart.{uF, uV} T B S δ σ v Q (compactRestriction x) := by
  let := T.topology
  have h := inverseCompactChart_apply (0 : Fin B.length → ℂ) (fun t =>
      refinementSourceEquiv T B S (refinedBlocks T B S δ v) δ v t (fun _ => Iso.refl _))
    (mapCompactChart (refinementCoefficientEval.{uF, max uF uV} T B S (refinedBlocks T B S δ v) δ v
      (fun _ => Iso.refl _)))
    (fun z x => compactRestriction_refinementSourceEquiv.{uF, max uF uV} T B S
      (refinedBlocks T B S δ v) δ v (fun _ => Iso.refl _) z x) t x
  exact (congrArg (compactBlockMap (π := refinedBlocks T B S δ v) (π' := localImage T B S δ σ v Q)
    (fun g => localImageQuot T B S δ σ v Q g)) h).symm

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 4000000 in
theorem compactRestriction_reversalEmb (t : Fin B.length → ℂ)
    (x : induced T B (localImage T B S δ σ v Q) t) :
    compactRestriction (reversalEmb.{uF, uV} T B S δ σ v Q t x) =
      reversalEmbChart.{uF, uV} T B S δ σ v Q (compactRestriction x) := by
  change compactRestriction (blockDiagonalTargetCast T B S δ σ (shiftedInner B S v t)
    (localImageEmbedding.{uF, uV} T B S δ σ v Q t x)) = _
  rw [blockDiagonalTargetCast, compactRestriction_inducedCast]
  exact congrArg (mapCompactChart _)
    (compactRestriction_localImageEmbedding.{uF, uV} T B S δ σ v Q t x)

theorem reversalQuot_surjective (t : Fin B.length → ℂ) :
    Function.Surjective (reversalQuot.{uF, uV} T B S δ σ v Q t) := by
  let := T.topology
  intro z
  obtain ⟨f, rfl⟩ := localImageQuotMap_surjective.{uF, uV} T B S δ σ v Q t z
  refine ⟨refinementSourceEquiv T B S (refinedBlocks T B S δ v) δ v t (fun _ => Iso.refl _) f, ?_⟩
  change localImageQuotMap.{uF, uV} T B S δ σ v Q t
    ((refinementSourceEquiv T B S (refinedBlocks T B S δ v) δ v t (fun _ => Iso.refl _)).symm
      (refinementSourceEquiv T B S (refinedBlocks T B S δ v) δ v t (fun _ => Iso.refl _) f)) = _
  rw [Representation.Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
theorem reversalEmb_injective (t : Fin B.length → ℂ) :
    Function.Injective (reversalEmb.{uF, uV} T B S δ σ v Q t) := by
  let := T.topology
  exact (blockDiagonalTargetCast T B S δ σ (shiftedInner B S v t)).injective.comp
    (localImageEmbedding_injective.{uF, uV} T B S δ σ v Q t)

theorem reversalEmb_heq (t : Fin B.length → ℂ) (x : induced T B (localImage T B S δ σ v Q) t) :
    HEq (reversalEmb.{uF, uV} T B S δ σ v Q t x) (localImageEmbedding.{uF, uV} T B S δ σ v Q t x) :=
  inducedCast_heq.{uF, max uF uV} T _ _ _ _

theorem reversalEmb_heq_apply (t : Fin B.length → ℂ)
    (x : induced T B (localImage T B S δ σ v Q) t) :
    HEq (reversalEmb.{uF, uV} T B S δ σ v Q t x)
      (refinementSourceEquiv T B (blockDiagonalRefinement B S σ)
        (refinedBlocks T B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
        (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) t (fun _ => Iso.refl _)
        (inducedBlockMap (B := B) (π := localImage T B S δ σ v Q)
          (π' := refinedBlocks T B (blockDiagonalRefinement B S σ)
            (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
          (localImageIncl T B S δ σ v Q) t x)) :=
  inducedCast_heq.{uF, max uF uV} T _ _ _ _

end Maps

section Factor

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ)
  {κ : Type} [Fintype κ]

local notation "𝕋" => F.canonicalTopologicalData

private theorem isEntire_continuous'' {c : (κ → ℂ) → ℂ} (hc : IsEntire c) : Continuous c :=
  continuousOn_univ.mp hc.continuousOn

theorem RationalFamily.num_eq_denAt_smul_value {B₁ B₂ : BlockShape N}
    {π₁ : Blocks.{uF, uV} 𝕋 B₁} {π₂ : Blocks.{uF, uV} 𝕋 B₂}
    {θ₁ : (κ → ℂ) → Fin B₁.length → ℂ} {θ₂ : (κ → ℂ) → Fin B₂.length → ℂ}
    (P : RationalFamily π₁ π₂ θ₁ θ₂) (t : κ → ℂ) (ht : P.denAt t ≠ 0) (x) :
    P.num t x = P.denAt t • P.value t x := by
  rw [RationalFamily.value, Representation.IntertwiningMap.smul_apply, smul_smul,
    mul_inv_cancel₀ ht, one_smul]

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- Where a full normalized presentation of a block-diagonal permutation is regular, its
numerator is the denominator times the embedding of the images of the inner values after the
quotient maps. -/
theorem blockDiagonal_num_localImage_of_regular
    (hδ : ∀ g j, letI := (𝕋).topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible)
    (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (hQ : ∀ g, IsNormalizedPresentation F ψ ν (σ g) (δ g) (Q g))
    (hQv : ∀ g, (Q g).IsRegularAt (fun j => (v g j : ℂ)))
    (P : RationalFamily (Parabolic.flattenedSmoothFamily F 𝕋 B S δ)
      (permutedBlocks (blockDiagonalPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F 𝕋 B S δ))
      id (permutedParameter (blockDiagonalPermutation B S σ)))
    (hP : IsNormalizedPresentation F ψ ν (blockDiagonalPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F 𝕋 B S δ) P)
    (t : Fin B.length → ℂ) (ht : P.IsRegularAt (flatParameter B S (shiftedInner B S v t)))
    (f : induced 𝕋 B (refinedBlocks 𝕋 B S δ v) t) :
    P.num (flatParameter B S (shiftedInner B S v t))
        (refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ v) δ v t (fun _ => Iso.refl _) f) =
      P.denAt (flatParameter B S (shiftedInner B S v t)) •
        blockDiagonalTargetCast 𝕋 B S δ σ (shiftedInner B S v t)
          (localImageEmbedding.{uF, uV} 𝕋 B S δ σ v Q t
            (localImageQuotMap.{uF, uV} 𝕋 B S δ σ v Q t f)) := by
  rw [RationalFamily.num_eq_denAt_smul_value P _ ht]
  congr 1
  exact blockDiagonal_value_localImage.{uF, uV} ψ ν B S δ σ v hδ Q hQ hQv P hP t ht f

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- Along an affine family of outer parameters, the numerator of a full normalized presentation
of a block-diagonal permutation, regular somewhere on the family, is at every point the
denominator times the embedding of the images of the inner values after the quotient maps. -/
theorem blockDiagonal_num_localImage
    (hδ : ∀ g j, letI := (𝕋).topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible)
    (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (hQ : ∀ g, IsNormalizedPresentation F ψ ν (σ g) (δ g) (Q g))
    (hQv : ∀ g, (Q g).IsRegularAt (fun j => (v g j : ℂ)))
    (P : RationalFamily (Parabolic.flattenedSmoothFamily F 𝕋 B S δ)
      (permutedBlocks (blockDiagonalPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F 𝕋 B S δ))
      id (permutedParameter (blockDiagonalPermutation B S σ)))
    (hP : IsNormalizedPresentation F ψ ν (blockDiagonalPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F 𝕋 B S δ) P)
    (μ : (κ → ℂ) → Fin B.length → ℂ) (c : Fin B.length → ℂ) (nμ : Fin B.length → κ → ℤ)
    (hμ : ∀ t, μ t = fun g => c g + ∑ i, (nμ g i : ℂ) * t i)
    (s₁ : κ → ℂ) (hP₁ : P.IsRegularAt (refinedParameter B S v (μ s₁)))
    (s : κ → ℂ) (f : induced 𝕋 B (refinedBlocks 𝕋 B S δ v) (μ s)) :
    P.num (flatParameter B S (shiftedInner B S v (μ s)))
        (refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ v) δ v (μ s) (fun _ => Iso.refl _) f) =
      P.denAt (flatParameter B S (shiftedInner B S v (μ s))) •
        blockDiagonalTargetCast 𝕋 B S δ σ (shiftedInner B S v (μ s))
          (localImageEmbedding.{uF, uV} 𝕋 B S δ σ v Q (μ s)
            (localImageQuotMap.{uF, uV} 𝕋 B S δ σ v Q (μ s) f)) := by
  -- the restriction of `P` along the affine family
  let R := P.affineRestrict (fun t => refinedParameter B S v (μ t)) _ _
    (refinedParameter_comp_affine B S v μ c nμ hμ) ⟨s₁, hP₁⟩
  have hR (t : κ → ℂ) : R.denAt t = P.denAt (flatParameter B S (shiftedInner B S v (μ t))) :=
    P.denAt_affineRestrict _ _ _ (refinedParameter_comp_affine B S v μ c nμ hμ) ⟨s₁, hP₁⟩ t
  have hnum (t : κ → ℂ)
      (x : induced 𝕋 (B.flatten S) (Parabolic.flattenedSmoothFamily F 𝕋 B S δ)
        (flatParameter B S (shiftedInner B S v (μ t)))) :
      compactRestriction (P.num (flatParameter B S (shiftedInner B S v (μ t))) x) =
        R.chartNumerator (parameterPoint 𝕋 t) (compactRestriction x) :=
    R.chart t x
  -- the fixed chart maps
  let c₁ := mapCompactChart (refinementCoefficientEval.{uF, max uF uV} 𝕋 B S
    (refinedBlocks 𝕋 B S δ v) δ v (fun _ => Iso.refl _))
  have hsrc (t : Fin B.length → ℂ) (x : induced 𝕋 B (refinedBlocks 𝕋 B S δ v) t) :
      compactRestriction (refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ v) δ v t
        (fun _ => Iso.refl _) x) = c₁ (compactRestriction x) :=
    compactRestriction_refinementSourceEquiv.{uF, max uF uV} 𝕋 B S (refinedBlocks 𝕋 B S δ v) δ v
      (fun _ => Iso.refl _) t x
  let L := (mapCompactChart (blockTensorCast.{uF, max uF uV} 𝕋 (blockDiagonal_target_shape B S σ)
      (blockDiagonal_target_blocks_heq.{uF, max uF uV} 𝕋 B S δ σ)).toLinearMap).comp
    ((localImageChart.{uF, uV} 𝕋 B S δ σ v Q).comp
      (compactBlockMap (π := refinedBlocks 𝕋 B S δ v) (π' := localImage 𝕋 B S δ σ v Q)
        (fun g => localImageQuot 𝕋 B S δ σ v Q g)))
  have hchart (t : Fin B.length → ℂ) (x : induced 𝕋 B (refinedBlocks 𝕋 B S δ v) t) :
      compactRestriction (blockDiagonalTargetCast 𝕋 B S δ σ (shiftedInner B S v t)
        (localImageEmbedding.{uF, uV} 𝕋 B S δ σ v Q t
          (localImageQuotMap.{uF, uV} 𝕋 B S δ σ v Q t x))) = L (compactRestriction x) := by
    rw [blockDiagonalTargetCast, compactRestriction_inducedCast]
    exact congrArg (mapCompactChart _)
      (compactRestriction_localImageEmbedding.{uF, uV} 𝕋 B S δ σ v Q t _)
  have hL (t : κ → ℂ) (x : induced 𝕋 B (refinedBlocks 𝕋 B S δ v) (μ t)) :
      compactRestriction (P.num (flatParameter B S (shiftedInner B S v (μ t)))
        (refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ v) δ v (μ t) (fun _ => Iso.refl _) x)) =
        R.chartNumerator (parameterPoint 𝕋 t) (c₁ (compactRestriction x)) :=
    (hnum t _).trans (congrArg (R.chartNumerator (parameterPoint 𝕋 t)) (hsrc (μ t) x))
  have hRt (t : κ → ℂ) (x : induced 𝕋 B (refinedBlocks 𝕋 B S δ v) (μ t)) :
      compactRestriction (P.denAt (flatParameter B S (shiftedInner B S v (μ t))) •
        blockDiagonalTargetCast 𝕋 B S δ σ (shiftedInner B S v (μ t))
          (localImageEmbedding.{uF, uV} 𝕋 B S δ σ v Q (μ t)
            (localImageQuotMap.{uF, uV} 𝕋 B S δ σ v Q (μ t) x))) =
        R.denAt t • L (compactRestriction x) := by
    rw [map_smul, hchart, hR]
  -- a nonempty open set of regular points
  have hopen : IsOpen {u : κ → ℂ | R.denAt u ≠ 0} :=
    isOpen_ne_fun (isEntire_continuous'' (isEntire_regularEval 𝕋 R.den)) continuous_const
  have hne : {u : κ → ℂ | R.denAt u ≠ 0}.Nonempty := by
    refine ⟨s₁, ?_⟩
    show R.denAt s₁ ≠ 0
    rw [hR]
    exact hP₁
  apply compactRestriction_injective
  rw [hL, hRt]
  have hφ := compactRestriction_mem_chartRange f
  generalize compactRestriction f = φ at hφ ⊢
  have hΨ : IsEntireFamily (fun u => R.chartNumerator (parameterPoint 𝕋 u) (c₁ φ) - R.denAt u • L φ) :=
    (R.isEntireFamily_chartNumerator (c₁ φ)).sub
      ((IsEntireFamily.const (L φ)).smul (isEntire_regularEval 𝕋 R.den))
  have hz := hΨ.eq_zero_of_eqOn_open hopen hne (fun u hu => by
    obtain ⟨f', hf'⟩ := exists_compactRestriction_eq hφ (μ u)
    have hu' : P.IsRegularAt (flatParameter B S (shiftedInner B S v (μ u))) := by
      have hu'' : R.denAt u ≠ 0 := hu
      rw [hR] at hu''
      exact hu''
    have h := congrArg compactRestriction
      (blockDiagonal_num_localImage_of_regular.{uF, uV} ψ ν B S δ σ v hδ Q hQ hQv P hP (μ u) hu' f')
    rw [hL, hRt, hf'] at h
    exact sub_eq_zero.mpr h) s
  exact sub_eq_zero.mp hz

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- The factorization `num = den • reversalEmb ∘ reversalQuot` of the affine restriction of a
full normalized presentation of a block-diagonal permutation. -/
theorem blockDiagonal_affineRestrict_num
    (hδ : ∀ g j, letI := (𝕋).topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible)
    (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (hQ : ∀ g, IsNormalizedPresentation F ψ ν (σ g) (δ g) (Q g))
    (hQv : ∀ g, (Q g).IsRegularAt (fun j => (v g j : ℂ)))
    (P : RationalFamily (Parabolic.flattenedSmoothFamily F 𝕋 B S δ)
      (permutedBlocks (blockDiagonalPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F 𝕋 B S δ))
      id (permutedParameter (blockDiagonalPermutation B S σ)))
    (hP : IsNormalizedPresentation F ψ ν (blockDiagonalPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F 𝕋 B S δ) P)
    (μ : (κ → ℂ) → Fin B.length → ℂ) (c : Fin B.length → ℂ) (nμ : Fin B.length → κ → ℤ)
    (hμ : ∀ t, μ t = fun g => c g + ∑ i, (nμ g i : ℂ) * t i)
    (s₁ : κ → ℂ) (hP₁ : P.IsRegularAt (refinedParameter B S v (μ s₁))) (t : κ → ℂ) :
    (P.affineRestrict (fun t => refinedParameter B S v (μ t)) _ _
        (refinedParameter_comp_affine B S v μ c nμ hμ) ⟨s₁, hP₁⟩).num t =
      (P.affineRestrict (fun t => refinedParameter B S v (μ t)) _ _
        (refinedParameter_comp_affine B S v μ c nμ hμ) ⟨s₁, hP₁⟩).denAt t •
        (reversalEmb.{uF, uV} 𝕋 B S δ σ v Q (μ t)).comp
          (reversalQuot.{uF, uV} 𝕋 B S δ σ v Q (μ t)) := by
  let := (𝕋).topology
  rw [RationalFamily.denAt_affineRestrict]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ : ∃ f, refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ v) δ v (μ t)
      (fun _ => Iso.refl _) f = x :=
    ⟨_, Representation.Equiv.apply_symm_apply _ x⟩
  have h := blockDiagonal_num_localImage.{uF, uV} ψ ν B S δ σ v hδ Q hQ hQv P hP μ c nμ hμ s₁ hP₁ t f
  refine h.trans ?_
  change _ = P.denAt _ • blockDiagonalTargetCast 𝕋 B S δ σ (shiftedInner B S v (μ t))
    (localImageEmbedding.{uF, uV} 𝕋 B S δ σ v Q (μ t)
      (localImageQuotMap.{uF, uV} 𝕋 B S δ σ v Q (μ t)
        ((refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ v) δ v (μ t) (fun _ => Iso.refl _)).symm
          (refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ v) δ v (μ t) (fun _ => Iso.refl _) f))))
  rw [Representation.Equiv.symm_apply_apply]
  rfl

/-- A full normalized presentation of a block-diagonal permutation regular at the refined
parameters of any outer parameter, from presentations of the inner permutations regular at the
inner offsets (`blockDiagonalHolomorphy`, with the inner presentations shifted by the outer
parameter). -/
theorem exists_blockDiagonal_regular
    (hδ : ∀ g j, letI := (𝕋).topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible)
    (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (hQ : ∀ g, IsNormalizedPresentation F ψ ν (σ g) (δ g) (Q g))
    (hQv : ∀ g, (Q g).IsRegularAt (fun j => (v g j : ℂ))) (t : Fin B.length → ℂ) :
    ∃ P : RationalFamily (Parabolic.flattenedSmoothFamily F 𝕋 B S δ)
        (permutedBlocks (blockDiagonalPermutation B S σ)
          (Parabolic.flattenedSmoothFamily F 𝕋 B S δ))
        id (permutedParameter (blockDiagonalPermutation B S σ)),
      IsNormalizedPresentation F ψ ν (blockDiagonalPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F 𝕋 B S δ) P ∧
      P.IsRegularAt (refinedParameter B S v t) := by
  have h := blockDiagonalHolomorphy.{uF, uV} p F ψ ν B S δ hδ σ (shiftedInner B S v t) (fun g =>
    ⟨(Q g).centerShift (t g), (hQ g).centerShift (t g), by
      unfold RationalFamily.IsRegularAt
      rw [RationalFamily.centerShift_denAt]
      have he : (fun j => (t g + (v g j : ℂ)) - t g) = fun j => (v g j : ℂ) :=
        funext fun j => add_sub_cancel_left _ _
      change (Q g).denAt (fun j => (t g + (v g j : ℂ)) - t g) ≠ 0
      rw [he]
      exact hQv g⟩)
  obtain ⟨P, hP, hreg⟩ := h
  exact ⟨P, hP, hreg⟩

end Factor

end Langlands.NormalizedIntertwining
