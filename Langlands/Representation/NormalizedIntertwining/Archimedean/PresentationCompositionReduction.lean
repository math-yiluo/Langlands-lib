import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionIntegrability
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionHolomorphy
import Langlands.Group.GL.PermutationInversionComposition

/-!
# The composition of presentations, reduced to its inputs

Uniform moderate growth of the blocks, independence of the compact picture from the parameter,
admissibility of block inductions and the integrability of majorants give the composition
property of presentations of unnormalized intertwining operators for length-additive
products.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]

/-- Over `F`, the inputs give the composition property of presentations. -/
theorem unnormalizedPresentationCompositionReductionFor :
    UnnormalizedPresentationCompositionReductionFor F := by
  intro hA hB hC hMaj μ N B π hπ σ₁ σ₂ hlen hP₂' hP₁'
  obtain ⟨P₂, c₂, hP₂⟩ := hP₂'
  obtain ⟨P₁, c₁, hP₁⟩ := hP₁'
  have hcount : permutationInversionCount B.length (σ₁ * σ₂) =
      permutationInversionCount B.length σ₁ + permutationInversionCount B.length σ₂ := by
    simp only [permutationInversionCount_eq_card_permutationInversions]
    exact hlen
  have hinv := (permutationInversions_mul_of_length_additive σ₁ σ₂ hcount).1
  obtain ⟨cM, hcM⟩ := exists_integrable_intertwiningIntegrand hA hMaj μ π hπ (σ₁ * σ₂)
  have hπ' : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ₂ π) i).gkRep :=
    fun i => (hπ (σ₂⁻¹ i)).2
  have hσ₂ : Differentiable ℂ (permutedParameter (B := B) σ₂) := by
    change Differentiable ℂ fun (s : Fin B.length → ℂ) (i : Fin B.length) => s (σ₂⁻¹ i)
    fun_prop
  -- the compact pictures and a projection onto them
  let R := LinearMap.range (compactRestriction (π := π) (s := 0))
  obtain ⟨Q, hRQ⟩ := exists_isCompl R
  let p : CompactChart F B →ₗ[ℂ] CompactChart F B := R.subtype ∘ₗ R.projectionOnto Q hRQ
  have hp : ∀ (s : Fin B.length → ℂ) (f : inducedKFinite π s),
      p (compactRestriction f) = compactRestriction f := by
    intro s f
    have hmem : compactRestriction f ∈ R := by
      change _ ∈ LinearMap.range (compactRestriction (π := π) (s := 0))
      rw [hB N B π 0 s]
      exact LinearMap.mem_range_self _ f
    simp only [p, LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hRQ hmem,
      Submodule.subtype_apply]
  have hpR : ∀ φ, p φ ∈ R := fun φ => (R.projectionOnto Q hRQ φ).2
  -- the threshold
  let c : ℝ := max cM (max c₁ c₂)
  have hof₂ : ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length (σ₁ * σ₂), c < (s ij.1 - s ij.2).re) →
        ∀ ij ∈ permutationInversions B.length σ₂, c₂ < (s ij.1 - s ij.2).re := by
    intro s hs ij hij
    have hmem : ij ∈ permutationInversions B.length (σ₁ * σ₂) := by
      rw [hinv]
      exact Finset.mem_union_left _ hij
    exact lt_of_le_of_lt ((le_max_right c₁ c₂).trans (le_max_right cM _)) (hs ij hmem)
  have hof₁ : ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length (σ₁ * σ₂), c < (s ij.1 - s ij.2).re) →
        ∀ ij ∈ permutationInversions (permutedShape B σ₂).length σ₁,
          c₁ < (permutedParameter σ₂ s ij.1 - permutedParameter σ₂ s ij.2).re := by
    intro s hs ij hij
    have hmem : permutationOnPairs σ₂.symm ij ∈ permutationInversions B.length (σ₁ * σ₂) := by
      rw [hinv]
      exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ hij)
    exact lt_of_le_of_lt ((le_max_left c₁ c₂).trans (le_max_right cM _)) (hs _ hmem)
  have hofM : ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length (σ₁ * σ₂), c < (s ij.1 - s ij.2).re) →
        ∀ ij ∈ permutationInversions B.length (σ₁ * σ₂), cM < (s ij.1 - s ij.2).re :=
    fun s hs ij hij => lt_of_le_of_lt (le_max_left _ _) (hs ij hij)
  -- a point beyond the threshold
  let L : ℝ := |c| + 1
  let s₀ : Fin B.length → ℂ := fun i => -((L : ℂ) * ((i : ℕ) : ℂ))
  have hs₀ : ∀ ij ∈ permutationInversions B.length (σ₁ * σ₂), c < (s₀ ij.1 - s₀ ij.2).re := by
    intro ij hij
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2.1
    have h1 : (ij.1 : ℕ) + 1 ≤ (ij.2 : ℕ) := hlt
    have h2 : ((ij.1 : ℕ) : ℝ) + 1 ≤ ((ij.2 : ℕ) : ℝ) := by exact_mod_cast h1
    have hL0 : 0 ≤ L := by positivity
    have h3 := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ ((ij.2 : ℕ) : ℝ) - ((ij.1 : ℕ) : ℝ) by linarith) hL0
    have hc : c < L := by
      have := le_abs_self c
      change c < |c| + 1
      linarith
    simp only [s₀, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    linarith
  -- the composite presentation
  let P : MeromorphicFamily π (permutedBlocks (σ₁ * σ₂) π) id (permutedParameter (σ₁ * σ₂)) :=
    { den := fun t => P₁.den (permutedParameter σ₂ t) * P₂.den t
      den_differentiable := (P₁.den_differentiable.comp hσ₂).mul P₂.den_differentiable
      den_ne_zero := ⟨s₀, mul_ne_zero (hP₁ _ (hof₁ s₀ hs₀)).1 (hP₂ s₀ (hof₂ s₀ hs₀)).1⟩
      chartNumerator := fun t =>
        P₁.chartNumerator (permutedParameter σ₂ t) ∘ₗ P₂.chartNumerator t ∘ₗ p
      chartNumerator_differentiable := fun φ k m =>
        differentiable_chartNumerator_comp hB hC hπ' P₂ P₁ (permutedParameter σ₂) hσ₂ 0
          (hpR φ) k m
      num := fun t => HarishChandraPair.coefficientIntertwinersComp (P₂.num t)
        (P₁.num (permutedParameter σ₂ t))
      chart := fun t f => by
        have h1 := P₁.chart (permutedParameter σ₂ t) ((P₂.num t).1 f)
        have h2 := P₂.chart t f
        change compactRestriction ((P₁.num (permutedParameter σ₂ t)).1 ((P₂.num t).1 f)) =
          P₁.chartNumerator (permutedParameter σ₂ t) (P₂.chartNumerator t (p (compactRestriction f)))
        rw [hp, ← h2]
        exact h1 }
  refine ⟨P, c, fun s hs => ⟨mul_ne_zero (hP₁ _ (hof₁ s hs)).1 (hP₂ s (hof₂ s hs)).1, ?_⟩⟩
  have hcomp := isIntertwiningIntegral_comp B μ hcount π s (P₂.value s)
    (P₁.value (permutedParameter σ₂ s)) (hP₂ s (hof₂ s hs)).2 (hP₁ _ (hof₁ s hs)).2
    (hcM s (hofM s hs))
  have heq : P.value s = HarishChandraPair.coefficientIntertwinersComp (P₂.value s)
      (P₁.value (permutedParameter σ₂ s)) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    change (P₁.den (permutedParameter σ₂ s) * P₂.den s)⁻¹ •
        (P₁.num (permutedParameter σ₂ s)).1 ((P₂.num s).1 f) =
      (P₁.den (permutedParameter σ₂ s))⁻¹ •
        (P₁.num (permutedParameter σ₂ s)).1 ((P₂.den s)⁻¹ • (P₂.num s).1 f)
    rw [map_smul, smul_smul, mul_inv]
  rw [heq]
  exact hcomp

/-- The reduction of the composition property of presentations to its inputs, over `ℝ` and
over `ℂ`. -/
theorem unnormalizedPresentationCompositionReduction :
    UnnormalizedPresentationCompositionReduction :=
  ⟨unnormalizedPresentationCompositionReductionFor, unnormalizedPresentationCompositionReductionFor⟩

end Langlands.NormalizedIntertwining.Archimedean
