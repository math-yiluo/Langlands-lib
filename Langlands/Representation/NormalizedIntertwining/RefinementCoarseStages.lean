import Langlands.Representation.NormalizedIntertwining.RefinementZeroOuterStages

/-! # The shifted coarse stages of a refined intertwining integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric MeasureTheory Parabolic

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) (B : BlockShape N) (S : BlockRefinement B)
  (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, uV} T (S i))
  (v : ∀ i, Fin (S i).length → ℝ) (s : Fin B.length → ℂ)

set_option hygiene false in
set_option quotPrecheck false in
local notation "u" => (fun i j => s i + (v i j : ℂ))
set_option hygiene false in
set_option quotPrecheck false in
local notation "Y" => innerBlocks T B S δ u

/-- Write a shifted coarse source as the zero-parameter outer induction of
its individual shifted inner inductions. -/
def refinementSourceStages
    (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)) :
    letI := T.topology
    (induced T B π s).representation.Equiv (induced T B Y 0).representation :=
  letI := T.topology
  (coarseShiftedInducedEquiv T B S π δ v s e).trans
    (T.normalizedProductInducedEquiv B (zeroTwistEquiv T Y)).symm

/-- Flattening the shifted coarse stages gives the refinement of the source. -/
theorem refinementSourceEquiv_eq_coarseStages
    (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)) (f : induced T B π s) :
    letI := T.topology
    refinementSourceEquiv T B S π δ v s e f =
      coarseStagesEquiv T B S δ u (refinementSourceStages T B S π δ v s e f) := by
  let := T.topology
  let E := coarseShiftedInducedEquiv T B S π δ v s e
  let Z := T.normalizedProductInducedEquiv B (zeroTwistEquiv T Y)
  let P := blockStagesEquiv T B S δ u
  let x : type_of% (Z 0) := E f
  change P x = P (Z (Z.symm x))
  have h := Representation.Equiv.apply_symm_apply Z x
  exact congrArg (fun y : type_of% (Z 0) => P y) h.symm

variable (σ : Equiv.Perm (Fin B.length))

local notation "Bσ" => permutedShape B σ
local notation "Sσ" => permutedRefinement B S σ
set_option hygiene false in
set_option quotPrecheck false in
local notation "δσ" => (fun i => δ (σ⁻¹ i))
set_option hygiene false in
set_option quotPrecheck false in
local notation "vσ" => (fun i => v (σ⁻¹ i))
set_option hygiene false in
set_option quotPrecheck false in
local notation "uσ" => (fun i j => permutedParameter (B := B) σ s i + (v (σ⁻¹ i) j : ℂ))

set_option maxHeartbeats 600000 in
/-- The target refinement agrees with flattening the shifted coarse stages
of the permuted datum, after the canonical cast on the flat blocks. -/
theorem refinementTargetEquiv_heq_coarseStages
    (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
    (f : induced T Bσ (permutedBlocks σ π) (permutedParameter σ s)) :
    letI := T.topology
    HEq (refinementTargetEquiv T B S σ π δ v s e f)
      (coarseStagesEquiv T Bσ Sσ δσ uσ
        (refinementSourceStages T Bσ Sσ (permutedBlocks σ π) δσ vσ
          (permutedParameter σ s) (fun i => e (σ⁻¹ i)) f)) := by
  let := T.topology
  have h := refinementTargetEquiv_eq_inducedCast T B S σ π δ v s e f
  have hc := inducedCast_heq T (permutedShape_flatten B S σ)
    (permutedFlatten_family_heq B S σ T δ) (permutedFlatten_parameter_heq B S σ v s)
    (refinementSourceEquiv T Bσ Sσ (permutedBlocks σ π) δσ vσ
      (permutedParameter σ s) (fun i => e (σ⁻¹ i)) f)
  have hs := refinementSourceEquiv_eq_coarseStages T Bσ Sσ (permutedBlocks σ π) δσ vσ
    (permutedParameter σ s) (fun i => e (σ⁻¹ i)) f
  exact (heq_of_eq h).trans (hc.trans (heq_of_eq hs))

local notation "D" => B.flatten S
local notation "ρ" => flattenedSmoothFamily F T B S δ
local notation "τ" => refinedPermutation B S σ

set_option maxHeartbeats 600000 in
/-- The coarse integral obtained from the fine integral agrees pointwise
with it after the respective source and target sections are flattened. -/
theorem exists_intertwiningIntegral_coarseStages
    [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (A' : InducedMap T D ρ (refinedParameter B S v s) (permutedBlocks τ ρ)
      (permutedParameter τ (refinedParameter B S v s))) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure],
      (∀ i, (π i).IsAdmissible) →
      ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)),
        IsIntertwiningIntegral («T» := T) (B := D) μ τ ρ (refinedParameter B S v s) A' →
        ∃ A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s),
          IsIntertwiningIntegral («T» := T) (B := B) μ σ π s A ∧
          ∀ f : induced T B π s,
            HEq (A' (coarseStagesEquiv T B S δ u (refinementSourceStages T B S π δ v s e f)))
              (coarseStagesEquiv T Bσ Sσ δσ uσ
                (refinementSourceStages T Bσ Sσ (permutedBlocks σ π) δσ vσ
                  (permutedParameter σ s) (fun i => e (σ⁻¹ i)) (A f))) := by
  let := T.topology
  intro _ _ hπ e hA'
  obtain ⟨A, hA, h⟩ := exists_intertwiningIntegral_of_refinement T B S π δ v σ μ s A' hπ e hA'
  refine ⟨A, hA, fun f => ?_⟩
  have hs := refinementSourceEquiv_eq_coarseStages T B S π δ v s e f
  have ht := refinementTargetEquiv_heq_coarseStages T B S π δ v s σ e (A f)
  exact (heq_of_eq ((congrArg A' hs).symm.trans (h f))).trans ht

end Langlands.NormalizedIntertwining
