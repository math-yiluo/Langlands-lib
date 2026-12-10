import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapGeneric

/-!
# The move along a permutation of items on the items invariant

For arrangements `A`, `A'` whose items are those of `A` permuted by `σ`, the items invariant of
`A` implies that of `A'` (`segmentRunInvariant_move`), given the inputs of the swap move.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

theorem refinedPermutation_heq_of_eq {N : ℕ} (B : BlockShape N) {S S' : BlockRefinement B}
    (h : S = S') (σ : Equiv.Perm (Fin B.length)) :
    HEq (refinedPermutation B S σ) (refinedPermutation B S' σ) := by
  subst h
  rfl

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
  (σ : Equiv.Perm (Fin A.length)) (hl : A'.length = A.length)
  (hget : ∀ i : Fin A'.length, A'[i] = A[σ⁻¹ (Fin.cast hl i)])

/-- The move from the arrangement `A` to `A'`: the items invariant of `A` at `t₀` implies that of
`A'`. -/
def SegmentRunInvariantTransfer (t₀ : Fin m → ℂ) : Prop :=
  SegmentRunInvariant.{uF, uV} ψ ν n k π Qi hA w₁ t₀ (arrY n hA w₁) (arrY_spec n hA w₁) →
    SegmentRunInvariant.{uF, uV} ψ ν n k π Qi hA' w₁ t₀ (arrY n hA' w₁) (arrY_spec n hA' w₁)

/-- The member permutation of the swap, on the datum `y_A (w₁ (δ, λ))`. -/
def swapTau : Equiv.Perm (Fin (permutedShape (permutedShape (segmentShape n k) w₁)
    (arrY n hA w₁)).length) :=
  show Equiv.Perm (Fin (segmentShape n k).length) from arrPerm n hA' * (arrPerm n hA)⁻¹

include hl hget in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- The move along a permutation of the items on the items invariant of arrangements. -/
theorem segmentRunInvariant_move (hC : NormalizedCocycleStatement.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation)
    (t₀ : Fin m → ℂ)
    (P₀ : RationalFamily (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData (arrShape n hA)
        (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks F.canonicalTopologicalData n k π hA g)))
      (permutedBlocks (refinedPermutation (arrShape n hA)
          (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)) σ)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData (arrShape n hA)
          (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
          (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks F.canonicalTopologicalData n k π hA g)))) id
      (permutedParameter (refinedPermutation (arrShape n hA)
          (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)) σ)))
    (hP₀ : IsNormalizedPresentation F ψ ν (refinedPermutation (arrShape n hA)
          (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)) σ)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData (arrShape n hA)
        (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks F.canonicalTopologicalData n k π hA g))) P₀)
    (tstar : Fin m → ℂ)
    (hP₀reg : P₀.IsRegularAt (refinedParameter (arrShape n hA)
      (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
      (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA)) (arrCentre k tstar)))
    (hPair : HasRefinedPairPolynomials.{uF, uV} F ψ ν (arrShape n hA)
      (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
      (localImage F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
        (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA) (fun g => Qi A[g]))
      (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks F.canonicalTopologicalData n k π hA g))
      (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA)))
    (Q : RationalFamily (localImage F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
        (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA) (fun g => Qi A[g])) (permutedBlocks (B := arrShape n hA) (σ) (localImage F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
        (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA) (fun g => Qi A[g]))) id
      (permutedParameter (B := arrShape n hA) (σ)))
    (hQ : IsNormalizedPresentation F ψ ν (B := arrShape n hA) (σ) (localImage F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
        (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA) (fun g => Qi A[g])) Q)
    (hQreg : Q.IsRegularAt (arrCentre k t₀)) (hQs : Function.Surjective (Q.value (arrCentre k t₀)))
    (Z : RationalFamily (permutedBlocks w₁ (segmentBlocks F.canonicalTopologicalData k π)) (permutedBlocks ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks F.canonicalTopologicalData k π))) (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))
      (fun t => permutedParameter ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedParameter (B := segmentShape n k) w₁
        (segmentParameter k t))))
    (hZ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from swapTau n k w₁ hA hA') * arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks F.canonicalTopologicalData k π))) (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)) Z)
    (hZreg : Z.IsRegularAt t₀) :
    SegmentRunInvariantTransfer ψ ν n k π Qi w₁ hA hA' t₀ := by
  intro hinv
  have hB := arrTarget_shape_eq_nested n k hA w₁ (arrY n hA w₁) (arrY_spec n hA w₁)
  have hπB := arrTarget_blocks_heq_nested.{uF, uV} F.canonicalTopologicalData n k π hA w₁
    (arrY n hA w₁) (arrY_spec n hA w₁)
  have hθf := arrTarget_refinedParameter_heq n k hA w₁ (arrY n hA w₁) (arrY_spec n hA w₁)
  have hρ0 := refinedPermutation_arr_heq n hA hA' (σ) hl
    hget
  have hρ : HEq (refinedPermutation (arrShape n hA)
      (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
      (σ)) (swapTau n k w₁ hA hA') :=
    (refinedPermutation_heq_of_eq (arrShape n hA) (arrTargetRefinement_eq n hA)
      (σ)).trans hρ0
  have hX := hinv.choose_spec.1
  have hXreg := hinv.choose_spec.2.1
  have hXr := hinv.choose_spec.2.2.1
  have hXv := hinv.choose_spec.2.2.2
  have hδ : ∀ i j, letI := F.canonicalTopologicalData.topology
      IsAdmissible ((fun g : Fin A.length => permutedBlocks ((fun _ => Fin.revPerm) g)
        (arrBlocks F.canonicalTopologicalData n k π hA g)) i j).representation :=
    fun i j => (hπ _).2.1
  have hmain := swapMove_generic.{uF, uV} ψ ν hC (permutedBlocks w₁ (segmentBlocks F.canonicalTopologicalData k π)) (fun i => ⟨(hπ _).1, (hπ _).2.1⟩)
    (arrY n hA w₁) (swapTau n k w₁ hA hA') (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)) hinv.choose hX Z hZ t₀ hXreg hZreg
    hδ hPair
    (localImageIncl F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
      (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
      (arrSourceOffsets n k hA) (fun g => Qi A[g]))
    (localImageIncl_injective F.canonicalTopologicalData (arrShape n hA) (arrRefinement n hA)
      (arrBlocks F.canonicalTopologicalData n k π hA) (fun _ => Fin.revPerm)
      (arrSourceOffsets n k hA) (fun g => Qi A[g]))
    (σ) Q hQ (arrCentre k) (arrCentreConst k) arrCentreCoeff (arrCentre_affine k)
    hQreg hQs P₀ hP₀ tstar hP₀reg hB hπB hθf hρ hXr hXv
  have h1 := hmain.1
  have h2 := hmain.2
  have hmove := arrY_move n hA hA' w₁
  have hexZ := exists_restrictedPresentation_heq.{uF, uV} ψ ν rfl HEq.rfl
    (heq_of_eq hmove) HEq.rfl Z hZ
  have hX'' := hexZ.choose_spec.1
  have hZX'' := hexZ.choose_spec.2
  have hnum (t : Fin m → ℂ) (f) := RationalFamily.heq_num (κ := Fin m) rfl
    (permutedShape_heq_of_heq rfl (heq_of_eq hmove)) HEq.rfl
    (permutedBlocks_heq_of_heq rfl HEq.rfl (heq_of_eq hmove)) HEq.rfl
    (permutedParameterFun_heq_of_heq rfl HEq.rfl (heq_of_eq hmove)) hZX'' t (x₁ := f) (x₂ := f)
    HEq.rfl
  have hval (f) := RationalFamily.heq_value (κ := Fin m) rfl
    (permutedShape_heq_of_heq rfl (heq_of_eq hmove)) HEq.rfl
    (permutedBlocks_heq_of_heq rfl HEq.rfl (heq_of_eq hmove)) HEq.rfl
    (permutedParameterFun_heq_of_heq rfl HEq.rfl (heq_of_eq hmove)) hZX'' t₀ (x₁ := f) (x₂ := f)
    HEq.rfl
  refine ⟨hexZ.choose, hX'', ?_, fun t f => ?_, fun g'' => ?_⟩
  · change hexZ.choose.denAt t₀ ≠ 0
    rw [← (hnum t₀ 0).1]
    exact hZreg
  · have hg := (h1 t f).choose_spec
    have hel := exists_arr_elem_of_permuted.{uF, uV} F.canonicalTopologicalData n k π Qi hA hA' σ
      hl hget t (h1 t f).choose
    refine ⟨hel.choose, eq_of_heq ?_⟩
    refine (hnum t f).2.symm.trans ((heq_of_eq hg).trans ?_)
    refine (inducedCast_heq.{uF, max uF uV} F.canonicalTopologicalData _ _ _ _).trans ?_
    refine (arr_target_heq.{uF, uV} F.canonicalTopologicalData n k π Qi hA hA' σ hl hget t
      (h1 t f).choose hel.choose hel.choose_spec).trans ?_
    exact (inducedCast_heq.{uF, max uF uV} F.canonicalTopologicalData _ _ _ _).symm
  · have hel := exists_permuted_elem_of_arr.{uF, uV} F.canonicalTopologicalData n k π Qi hA hA' σ
      hl hget t₀ g''
    have hf := (h2 hel.choose).choose_spec
    refine ⟨(h2 hel.choose).choose, eq_of_heq ?_⟩
    refine (hval _).symm.trans ((heq_of_eq hf).trans ?_)
    refine (inducedCast_heq.{uF, max uF uV} F.canonicalTopologicalData _ _ _ _).trans ?_
    refine (arr_target_heq.{uF, uV} F.canonicalTopologicalData n k π Qi hA hA' σ hl hget t₀
      hel.choose g'' hel.choose_spec).trans ?_
    exact (inducedCast_heq.{uF, max uF uV} F.canonicalTopologicalData _ _ _ _).symm

end Instance

end Langlands.NormalizedIntertwining
