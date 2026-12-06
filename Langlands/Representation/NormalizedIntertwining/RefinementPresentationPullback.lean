import Langlands.Representation.NormalizedIntertwining.AffineParameterPullback
import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.NormalizedIntertwining.RefinementIntegralComparison

/-! # Pullback of intertwining presentations through block refinement -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis MeasureTheory

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))
  (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, max uF uV} T (S i))
  (v : ∀ i, Fin (S i).length → ℝ)
  (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))

local notation "fineShape" => B.flatten S
local notation "δD" => Parabolic.flattenedSmoothFamily F T B S δ
local notation "τ" => refinedPermutation B S σ
local notation "refinedAt" => refinedParameter B S v
local notation "πσ" => permutedBlocks (T := T) (B := B) σ π
local notation "δτ" => permutedBlocks (T := T) (B := fineShape) τ δD
local notation "targetEquiv" => fun s => refinementTargetEquiv T B S σ π δ v s e

variable (P : RationalFamily (T := T) (B := B.flatten S)
    (B' := permutedShape (B.flatten S) (refinedPermutation B S σ))
    (Parabolic.flattenedSmoothFamily F T B S δ)
    (permutedBlocks (T := T) (B := B.flatten S) (refinedPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F T B S δ))
    id (permutedParameter (B := B.flatten S) (refinedPermutation B S σ)))
  (hreg : ∃ s, P.IsRegularAt (refinedParameter B S v s))

/-- Restrict a refined rational presentation to the coarse parameters and
transport it through the source and target induction equivalences. -/
def refinementPullback : RationalFamily (T := T) (B := B) (B' := permutedShape B σ)
    π πσ id (permutedParameter σ) := by
  let := T.topology
  let b := (B.flattenBlockEquiv S).symm
  let targetParameter := fun s => permutedParameter τ (refinedAt s)
  exact RationalFamily.affinePullback (T := T) (B := fineShape) (B' := permutedShape fineShape τ)
    (C := B) (C' := permutedShape B σ) (ρ := π) (ρ' := πσ)
    (η := id) (η' := permutedParameter σ) (fun k => (b k).1) P
    (fun k => (v (b k).1 (b k).2 : ℂ))
    (fun s => (refinementSourceEquiv T B S π δ v s e).toIntertwiningMap)
    (fun s => (targetEquiv s).symm.toIntertwiningMap)
    (mapCompactChart (refinementCoefficientEval T B S π δ v e))
    (inverseCompactChart (T := T) (B := permutedShape B σ) (D := permutedShape fineShape τ)
      (π := πσ) (δ := δτ) (s := permutedParameter σ) (t := targetParameter)
      (0 : Fin B.length → ℂ) targetEquiv)
    (compactRestriction_refinementSourceEquiv T B S π δ v e)
    (fun s y => (inverseCompactChart_apply (T := T) (B := permutedShape B σ)
      (D := permutedShape fineShape τ) (π := πσ) (δ := δτ)
      (s := permutedParameter σ) (t := targetParameter) (0 : Fin B.length → ℂ) targetEquiv
      (mapCompactChart (refinementTargetCoefficientEval T B S σ π δ v e))
      (compactRestriction_refinementTargetEquiv T B S σ π δ v e) s y).symm)
    hreg

theorem refinementPullback_denAt (s : Fin B.length → ℂ) :
    (refinementPullback T B S σ π δ v e P hreg).denAt s = P.denAt (refinedAt s) :=
  regularEval_affinePullback T _ _ P.den s

theorem refinementPullback_num_apply (s : Fin B.length → ℂ) (f : induced T B π s) :
    letI := T.topology
    (refinementPullback T B S σ π δ v e P hreg).num s f =
      (targetEquiv s).symm (P.num (refinedAt s) (refinementSourceEquiv T B S π δ v s e f)) := rfl

theorem refinementPullback_value_apply (s : Fin B.length → ℂ) (f : induced T B π s) :
    letI := T.topology
    (refinementPullback T B S σ π δ v e P hreg).value s f =
      (targetEquiv s).symm (P.value (refinedAt s) (refinementSourceEquiv T B S π δ v s e f)) := by
  let := T.topology
  change _ = (targetEquiv s).symm (P.value (refinedAt s) (refinementSourceEquiv T B S π δ v s e f))
  rw [RationalFamily.value, Representation.IntertwiningMap.smul_apply,
    refinementPullback_denAt, refinementPullback_num_apply]
  exact (map_smul (targetEquiv s).symm _ _).symm

variable [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}

/-- An unnormalized presentation for the refined permutation is regular at
some parameter in the affine image of the coarse parameter space. -/
theorem exists_regular_refinedParameter_of_unnormalized
    (hP : IsUnnormalizedPresentation (T := T) (B := B.flatten S) μ τ δD P) :
    ∃ s : Fin B.length → ℂ, P.IsRegularAt (refinedParameter B S v s) := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨c', hc'⟩ := exists_refinedChamber_bound B S σ v c
  obtain ⟨s, hs⟩ := exists_inversionChamber σ c'
  exact ⟨s, (hc (refinedAt s) (hc' s hs)).1⟩

/-- The pullback of a refined unnormalized presentation presents the coarse
unnormalized operator for the same Haar measure. -/
theorem isUnnormalizedPresentation_refinementPullback
    (hP : IsUnnormalizedPresentation (T := T) (B := B.flatten S) μ τ δD P) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure], (∀ i, (π i).IsAdmissible) →
      IsUnnormalizedPresentation μ σ π (refinementPullback T B S σ π δ v e P hreg) := by
  let := T.topology
  intro _ _ hπ
  obtain ⟨c, hc⟩ := hP
  obtain ⟨c', hc'⟩ := exists_refinedChamber_bound B S σ v c
  refine ⟨c', fun s hs => ?_⟩
  obtain ⟨hregular, hIntegral⟩ := hc (refinedAt s) (hc' s hs)
  constructor
  · rwa [RationalFamily.IsRegularAt, refinementPullback_denAt]
  apply isIntertwiningIntegral_of_refinement T B σ S π δ v s
    μ _ (P.value (refinedAt s)) hπ e _ hIntegral
  intro f
  rw [refinementPullback_value_apply, Representation.Equiv.apply_symm_apply]

end Langlands.NormalizedIntertwining
