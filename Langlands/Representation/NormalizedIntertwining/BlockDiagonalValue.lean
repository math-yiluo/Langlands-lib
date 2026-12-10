import Langlands.Representation.NormalizedIntertwining.BlockDiagonalNormalization
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness

/-!
# Values of normalized operators of block-diagonal permutations

At a point where the inner normalized operators are holomorphic, the value of the normalized
operator of a block-diagonal permutation is obtained by inducing the inner values in stages.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section General

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g)) (σ : ∀ g, Equiv.Perm (Fin (S g).length))
  (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))

/-- The operator induced in stages from inner maps at the inner parameters of `t`. -/
def stagesOperator (t : Fin (B.flatten S).length → ℂ)
    (A : ∀ g, InducedMap T (S g) (δ g) (unflatParameter B S t g) (permutedBlocks (σ g) (δ g))
      (permutedParameter (σ g) (unflatParameter B S t g))) :
    InducedMap T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) t
      (permutedBlocks (blockDiagonalPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F T B S δ))
      (permutedParameter (blockDiagonalPermutation B S σ) t) :=
  letI := T.topology
  let v := unflatParameter B S t
  (familyCastOut T B S δ σ t).toIntertwiningMap.comp
    ((blockDiagonalTargetCast T B S δ σ v).toIntertwiningMap.comp
      ((coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g))
          (fun g => permutedParameter (σ g) (v g))).toIntertwiningMap.comp
        ((inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
            (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
              (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
            (fun g => A g) 0).comp
          ((coarseStagesEquiv T B S δ v).symm.toIntertwiningMap.comp
            (familyCastIn T B S δ t).toIntertwiningMap))))

theorem stagesNumerator_eq_stagesOperator (t : Fin (B.flatten S).length → ℂ) :
    stagesNumerator T B S δ σ Q t =
      stagesOperator T B S δ σ t (fun g => (Q g).num (unflatParameter B S t g)) :=
  rfl

set_option maxHeartbeats 1000000 in
theorem stagesOperator_smul (t : Fin (B.flatten S).length → ℂ) (c : Fin B.length → ℂ)
    (A : ∀ g, InducedMap T (S g) (δ g) (unflatParameter B S t g) (permutedBlocks (σ g) (δ g))
      (permutedParameter (σ g) (unflatParameter B S t g))) :
    stagesOperator T B S δ σ t (fun g => c g • A g) =
      (∏ g, c g) • stagesOperator T B S δ σ t A := by
  let := T.topology
  let v := unflatParameter B S t
  have hInd := inducedBlockMap_smul (B := B) (π := innerBlocks T B S δ v)
    (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
      (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
    c (fun g => A g) 0
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  let x := (coarseStagesEquiv T B S δ v).symm (familyCastIn T B S δ t f)
  have hx := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hInd) x
  change familyCastOut T B S δ σ t (blockDiagonalTargetCast T B S δ σ v
      (coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g))
        (inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
          (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
            (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
          (fun g => c g • A g) 0 x))) =
    (∏ g, c g) • familyCastOut T B S δ σ t (blockDiagonalTargetCast T B S δ σ v
      (coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g))
        (inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
          (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
            (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
          (fun g => A g) 0 x)))
  change inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => c g • A g) 0 x =
    (∏ g, c g) • inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => A g) 0 x at hx
  rw [hx, map_smul, map_smul, map_smul]

/-- The value of the family in stages: the inner values induced in stages. -/
theorem stagesFamily_value (t : Fin (B.flatten S).length → ℂ) :
    (stagesFamily T B S δ σ Q).value t =
      stagesOperator T B S δ σ t (fun g => (Q g).value (unflatParameter B S t g)) := by
  rw [RationalFamily.value, stagesFamily_denAt]
  change _ • stagesNumerator T B S δ σ Q t = _
  rw [stagesNumerator_eq_stagesOperator]
  change _ = stagesOperator T B S δ σ t
    (fun g => ((Q g).denAt (unflatParameter B S t g))⁻¹ • (Q g).num (unflatParameter B S t g))
  rw [stagesOperator_smul, Finset.prod_inv_distrib]

end General

section Flat

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g)) (σ : ∀ g, Equiv.Perm (Fin (S g).length))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2000000 in
/-- At a flattened parameter the operator in stages is induction in stages of the inner maps,
without parameter casts. -/
theorem stagesOperator_flat (u : ∀ g, Fin (S g).length → ℂ)
    (A : ∀ (v : ∀ g, Fin (S g).length → ℂ) g, InducedMap T (S g) (δ g) (v g)
      (permutedBlocks (σ g) (δ g)) (permutedParameter (σ g) (v g)))
    (F' : induced T B (innerBlocks T B S δ u) 0) :
    stagesOperator T B S δ σ (flatParameter B S u)
        (A (unflatParameter B S (flatParameter B S u))) (coarseStagesEquiv T B S δ u F') =
      blockDiagonalTargetCast T B S δ σ u
        (coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (u g))
          (inducedBlockMap (B := B) (π := innerBlocks T B S δ u)
            (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
              (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (u g)))
            (fun g => A u g) 0 F')) := by
  let := T.topology
  have key : ∀ (v : ∀ g, Fin (S g).length → ℂ) (hv : v = u)
      (hp : flatParameter B S v = flatParameter B S u),
      (inducedCast T rfl HEq.rfl
          (heq_of_eq (congrArg (permutedParameter (blockDiagonalPermutation B S σ)) hp)))
        (blockDiagonalTargetCast T B S δ σ v
          (coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
            (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g))
            (inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
              (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
                (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
              (fun g => A v g) 0
              ((coarseStagesEquiv T B S δ v).symm
                (inducedCast T rfl HEq.rfl (heq_of_eq hp.symm)
                  (coarseStagesEquiv T B S δ u F')))))) =
      blockDiagonalTargetCast T B S δ σ u
        (coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (u g))
          (inducedBlockMap (B := B) (π := innerBlocks T B S δ u)
            (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
              (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (u g)))
            (fun g => A u g) 0 F')) := by
    intro v hv hp
    subst hv
    change blockDiagonalTargetCast T B S δ σ v
        (coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g))
          (inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
            (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
              (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
            (fun g => A v g) 0
            ((coarseStagesEquiv T B S δ v).symm (coarseStagesEquiv T B S δ v F')))) = _
    rw [Representation.Equiv.symm_apply_apply]
  exact key _ (unflat_flatParameter B S u) (flatParameter_unflat B S (flatParameter B S u))

end Flat

section Normalized

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length))

/-- The value of the normalized operator of a block-diagonal permutation at a point where the
inner normalized operators are holomorphic is induced in stages from the inner values. -/
theorem blockDiagonal_normalized_value
    (hδ : ∀ g j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible)
    (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (hQ : ∀ g, IsNormalizedPresentation F ψ ν (σ g) (δ g) (Q g))
    (P : RationalFamily (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (permutedBlocks (blockDiagonalPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ))
      id (permutedParameter (blockDiagonalPermutation B S σ)))
    (hP : IsNormalizedPresentation F ψ ν (blockDiagonalPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ) P)
    (t : Fin (B.flatten S).length → ℂ) (hPt : P.IsRegularAt t)
    (hQt : ∀ g, (Q g).IsRegularAt (unflatParameter B S t g)) :
    P.value t = stagesOperator F.canonicalTopologicalData B S δ σ t
      (fun g => (Q g).value (unflatParameter B S t g)) := by
  have hS := isNormalizedPresentation_stagesFamily ψ ν B S δ σ hδ Q hQ
  have hcross := normalizedPresentation_cross_eq hP hS t
  have hSt : (stagesFamily F.canonicalTopologicalData B S δ σ Q).IsRegularAt t := by
    change (stagesFamily F.canonicalTopologicalData B S δ σ Q).denAt t ≠ 0
    rw [stagesFamily_denAt]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => hQt g
  rw [RationalFamily.value_eq_of_cross_eq P _ hcross hPt hSt, stagesFamily_value]

/-- The value at a flattened parameter, applied to a section built in stages. -/
theorem blockDiagonal_normalized_value_flat
    (hδ : ∀ g j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible)
    (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (hQ : ∀ g, IsNormalizedPresentation F ψ ν (σ g) (δ g) (Q g))
    (P : RationalFamily (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (permutedBlocks (blockDiagonalPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ))
      id (permutedParameter (blockDiagonalPermutation B S σ)))
    (hP : IsNormalizedPresentation F ψ ν (blockDiagonalPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ) P)
    (u : ∀ g, Fin (S g).length → ℂ) (hPt : P.IsRegularAt (flatParameter B S u))
    (hQt : ∀ g, (Q g).IsRegularAt (u g))
    (F' : induced F.canonicalTopologicalData B (innerBlocks F.canonicalTopologicalData B S δ u) 0) :
    P.value (flatParameter B S u) (coarseStagesEquiv F.canonicalTopologicalData B S δ u F') =
      blockDiagonalTargetCast F.canonicalTopologicalData B S δ σ u
        (coarseStagesEquiv F.canonicalTopologicalData B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (u g))
          (inducedBlockMap (B := B) (π := innerBlocks F.canonicalTopologicalData B S δ u)
            (π' := innerBlocks F.canonicalTopologicalData B (blockDiagonalRefinement B S σ)
              (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (u g)))
            (fun g => (Q g).value (u g)) 0 F')) := by
  have hQt' : ∀ g, (Q g).IsRegularAt
      (unflatParameter B S (flatParameter B S u) g) := by
    rw [unflat_flatParameter]
    exact hQt
  rw [blockDiagonal_normalized_value ψ ν B S δ σ hδ Q hQ P hP _ hPt hQt']
  exact stagesOperator_flat F.canonicalTopologicalData B S δ σ u
    (fun v g => (Q g).value (v g)) F'

end Normalized

end Langlands.NormalizedIntertwining
