import Langlands.Representation.NormalizedIntertwining.RefinementZeroOuterStages

/-! # Convergent integrals at zero outer parameters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric MeasureTheory Parabolic

universe uF uV

private theorem inducedBlockMap_refl_apply {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    (T : F.TopologicalData) (B : BlockShape N) (π : Blocks.{uF, uV} T B)
    (s : Fin B.length → ℂ) (f : induced T B π s) :
    letI := T.topology
    inducedBlockMap (B := B) (π := π) (π' := π)
      (fun i => (Representation.Equiv.refl (π i).representation).toIntertwiningMap) s f = f := by
  let := T.topology
  apply induced_ext
  intro g
  rw [inducedEval_inducedBlockMap]
  change PiTensorProduct.map (fun _ => LinearMap.id) (inducedEval f g) = _
  rw [PiTensorProduct.map_id]
  rfl

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) (B : BlockShape N) (S : BlockRefinement B)
  (w : Equiv.Perm (Fin B.length)) (δ : ∀ i, Blocks.{uF, uV} T (S i))
  (v : ∀ i, Fin (S i).length → ℝ)

set_option hygiene false in
set_option quotPrecheck false in
local notation "u" => (fun i j => (v i j : ℂ))
set_option hygiene false in
set_option quotPrecheck false in
local notation "Y" => innerBlocks T B S δ u
local notation "D" => B.flatten S
local notation "ρ" => flattenedSmoothFamily F T B S δ
local notation "τ" => refinedPermutation B S w

set_option maxHeartbeats 1500000 in
/-- Transport a fine intertwiner to the zero-parameter induction of the inner
blocks by conjugating with the refinement equivalences. -/
def coarseStagesZeroIntegralMap
    (M : InducedMap T D ρ (refinedParameter B S v 0) (permutedBlocks τ ρ)
      (permutedParameter τ (refinedParameter B S v 0))) :
    InducedMap T B Y 0 (permutedBlocks w Y) (permutedParameter w 0) :=
  let := T.topology
  let e := refinementIsoOfStages T B S Y δ v (fun i => Representation.Equiv.refl (Y i).representation)
  let E := refinementSourceEquiv T B S Y δ v 0 e
  let E' := refinementTargetEquiv T B S w Y δ v 0 e
  E'.symm.toIntertwiningMap.comp (M.comp E.toIntertwiningMap)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
/-- A convergent fine integral for an exchange of whole blocks gives the
coarse integral on the induced inner blocks and agrees with it in stages. -/
theorem exists_intertwiningIntegral_coarseStages_zero
    [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (A' : InducedMap T D ρ (flatParameter B S u) (permutedBlocks τ ρ)
      (permutedParameter τ (flatParameter B S u))) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure],
      (∀ i, (Y i).IsAdmissible) →
      IsIntertwiningIntegral («T» := T) (B := D) μ τ ρ (flatParameter B S u) A' →
      ∃ A : InducedMap T B Y 0 (permutedBlocks w Y) (permutedParameter w 0),
        IsIntertwiningIntegral («T» := T) (B := B) μ w Y 0 A ∧
        ∀ f, HEq (A' (coarseStagesEquiv T B S δ u f))
          (coarseStagesEquiv T (permutedShape B w) (permutedRefinement B S w)
            (fun i => δ (w⁻¹ i)) (fun i j => (v (w⁻¹ i) j : ℂ)) (A f)) := by
  let := T.topology
  intro _ _ hY hA'
  have ht : flatParameter B S u = refinedParameter B S v 0 := by
    funext j
    exact (zero_add _).symm
  have hTransport (t : Fin (B.flatten S).length → ℂ) (he : flatParameter B S u = t) :
      ∃ M : InducedMap T D ρ t (permutedBlocks τ ρ) (permutedParameter τ t),
        IsIntertwiningIntegral («T» := T) (B := D) μ τ ρ t M ∧
        ∀ (x : induced T D ρ (flatParameter B S u)) (y : induced T D ρ t),
          HEq x y → HEq (A' x) (M y) := by
    subst t
    exact ⟨A', hA', fun x y h => heq_of_eq (congrArg (fun z => A' z) (eq_of_heq h))⟩
  obtain ⟨M, hM, hCompare⟩ := hTransport (refinedParameter B S v 0) ht
  let q (i : Fin B.length) := Representation.Equiv.refl (Y i).representation
  let e := refinementIsoOfStages T B S Y δ v q
  let A := coarseStagesZeroIntegralMap T B S w δ v M
  have hEval (f : induced T B Y 0) :
      M (refinementSourceEquiv T B S Y δ v 0 e f) =
        refinementTargetEquiv T B S w Y δ v 0 e (A f) :=
    ((refinementTargetEquiv T B S w Y δ v 0 e).apply_symm_apply _).symm
  have hA := isIntertwiningIntegral_of_refinement T B w S Y δ v 0 μ A M hY e hEval hM
  refine ⟨A, hA, fun f => ?_⟩
  have hSource := refinementSourceEquiv_zero_heq_coarseStages T B S Y δ v q f
  have hTarget := refinementTargetEquiv_zero_heq_coarseStages T B S Y δ v q w (A f)
  rw [inducedBlockMap_refl_apply] at hSource
  have hi := inducedBlockMap_refl_apply T (permutedShape B w) (permutedBlocks w Y) 0 (A f)
  have hTarget' := congrArg (fun x : type_of% (A f) =>
    coarseStagesEquiv T (permutedShape B w) (permutedRefinement B S w)
      (fun i => δ (w⁻¹ i)) (fun i j => (v (w⁻¹ i) j : ℂ)) x) hi
  have hTargetEval := hTarget.trans (heq_of_eq hTarget')
  with_reducible_and_instances
    exact (hCompare _ _ hSource.symm).trans ((heq_of_eq (hEval f)).trans hTargetEval)

end Langlands.NormalizedIntertwining
