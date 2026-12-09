import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointOffRealImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointOrderedReduction

/-! # The discrete-series point assertions at distinct effective imaginary parts -/

open scoped Topology

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The two holomorphy assertions of MW §I.8, Lemma (ii), for the fine-source
strip and distinct effective imaginary parts of the segment centers. -/
def DiscreteSeriesPointOffRealHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) (e : S.Param → ℂ) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)) (d : Fin m → S.Param),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ S.IsParameter (π i) [d i] ∧ S.IsDiscrete (d i)) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    ∀ (σ u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ),
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let B := segmentShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := B) u⁻¹ (segmentBlocks k π)
    let θ' := fun t => permutedParameter (B := B) u⁻¹ (segmentParameter k (μ t))
    let C := permutedShape (permutedShape B u⁻¹) u
    let ρ := permutedBlocks (B := permutedShape B u⁻¹) u π'
    let θ := fun t => permutedParameter (B := permutedShape B u⁻¹) u (θ' t)
    let D := permutedShape C w
    let wρ := permutedBlocks (B := C) w ρ
    let wθ := fun t => permutedParameter (B := C) w (θ t)
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := C) w ρ) θ
    let H₄ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := C) (σ * w) ρ) θ
    let H₆ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := D) σ wρ) wθ
    (∀ i j, i < j → -1 < (θ' s i - θ' s j).re) →
    (∀ (i : Fin m) (a b : Fin (k i + 1)), a < b →
      σ (segmentPosition k ⟨i, a⟩) < σ (segmentPosition k ⟨i, b⟩)) →
    Function.Injective (fun i => (μ s i + e (d i)).im) →
    IsHolomorphicAt H₄ s ∧
    ∀ (E : ∀ t : Fin m → ℂ, InducedMap (B := segmentBlockShape n k) J t (B' := D) wρ (wθ t)),
      (∃ j : CompactChart F (segmentBlockShape n k) →ₗ[ℂ] CompactChart F D,
        ∀ t f, compactRestriction ((E t).1 f) = j (compactRestriction f)) →
      (∀ t, Function.Injective (E t).1) →
      (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E t).1 = LinearMap.range A₂.1) →
      IsHolomorphicAt (IsPresentationThroughInducedMap H₆ E) s

private theorem eventually_injective_im {m : ℕ} {μ : (Fin m → ℂ) → Fin m → ℂ} {s : Fin m → ℂ}
    (hμ : Continuous μ) (b : Fin m → ℂ) (hs : Function.Injective (fun i => (μ s i + b i).im)) :
    ∀ᶠ t in 𝓝 s, Function.Injective (fun i => (μ t i + b i).im) := by
  have hcont (i : Fin m) : Continuous (fun t => (μ t i + b i).im) :=
    Complex.continuous_im.comp (((continuous_apply i).comp hμ).add continuous_const)
  have h : ∀ᶠ t in 𝓝 s, ∀ i j, i ≠ j → (μ t i + b i).im ≠ (μ t j + b j).im := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ hne => (hne hij).elim
    · have hne := (isOpen_ne_fun (hcont i) (hcont j)).eventually_mem (fun he => hij (hs he))
      exact hne.mono fun _ ht _ => ht
  filter_upwards [h] with t ht
  intro i j hij
  by_contra hne
  exact ht i j hne hij

set_option maxHeartbeats 3200000 in
/-- Image equality persists on a neighborhood and supplies the range condition
for the regular quotient presentation. -/
theorem discreteSeriesPointOffRealHolomorphyFor_of_images
    {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F} {e : S.Param → ℂ}
    (hI : DiscreteSeriesPointOffRealImageFor F S e)
    (hC : DiscreteSeriesRestrictedCocycleFor F S) (hD : DiscreteSeriesStrictStripRegularityFor F S)
    (hT : DiscreteSeriesInversionHolomorphyFor F S (Set.Ici 0))
    (hRealization : DiscreteSeriesSegmentRealizationFor F S)
    (hQuot : DiscreteSeriesQuotientRegularityViaImagesFor F S) :
    DiscreteSeriesPointOffRealHolomorphyFor F S e := by
  intro c m n k π d hπ x J hJ σ u s μ B w π' θ' C ρ θ D wρ wθ H₂ H₄ H₆ ha hb hsep
  have hπdisc i : (π i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (π i) y :=
    ⟨(hπ i).1, _, d i, (hπ i).2.1, (hπ i).2.2, rfl⟩
  have hπ' j : (π' j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (π' j) y :=
    hπdisc ((segmentPosition k).symm (u j)).1
  have hρ j : (ρ j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (ρ j) y :=
    hπ' (u⁻¹ j)
  have hμ : Differentiable ℂ μ := by
    refine differentiable_pi.2 fun j => ?_
    simp only [μ]
    fun_prop
  have hθ' : Differentiable ℂ θ' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [θ', permutedParameter, segmentParameter, μ]
    fun_prop
  have hθ : Differentiable ℂ θ :=
    differentiable_pi.2 fun j => differentiable_pi.1 hθ' (u⁻¹ j)
  let H₃ := IsRestrictedPresentation
    (IsNormalizedPresentation S c (B := permutedShape B u⁻¹) (w * u) π') θ'
  have hImage t := hI c m n k π d hπ u (Fin m) μ hμ t
  obtain ⟨_, t, ⟨U, hU, _⟩, R, hR, _⟩ :=
    discreteSeries_reversal_and_crossSegment_regularLocus hT c n k π hπdisc x σ u hb
  obtain ⟨hreg₂, E₀, ⟨j₀, hj₀⟩, hE₀, hE₀image⟩ := hRealization c m n k π hπdisc x J hJ u
  obtain ⟨P₃, hP₃, hP₃s⟩ := discreteSeries_restrictedHolomorphicAt (a := c) hD hπ' (w * u) hθ' s ha
  obtain ⟨P₅, hP₅, hP₅s⟩ := discreteSeries_restrictedHolomorphicAt (a := c)
    hD hπ' (σ * (w * u)) hθ' s ha
  have hQuotReg
      (E : ∀ t : Fin m → ℂ, InducedMap (B := segmentBlockShape n k) J t (B' := D) wρ (wθ t))
      (j : CompactChart F (segmentBlockShape n k) →ₗ[ℂ] CompactChart F D)
      (hj : ∀ t f, compactRestriction ((E t).1 f) = j (compactRestriction f))
      (hE : ∀ t, Function.Injective (E t).1)
      (hEimage : ∀ t A, IsValueAt H₂ t A → LinearMap.range (E t).1 = LinearMap.range A.1) :
      IsHolomorphicAt (IsPresentationThroughInducedMap H₆ E) s := by
    have hP₃reg : ∀ᶠ t in 𝓝 s, P₃.IsRegularAt t :=
      (isOpen_ne_fun P₃.den_differentiable.continuous continuous_const).eventually_mem hP₃s
    have hsurj : ∀ᶠ t in 𝓝 s, LinearMap.range (P₃.num t).1 = LinearMap.range (E t).1 := by
      filter_upwards [eventually_mem_realDifferenceStrip hθ'.continuous ha,
        eventually_injective_im hμ.continuous (fun i => e (d i)) hsep, hP₃reg] with t hat hsept hP₃t
      obtain ⟨P₂, hP₂, hP₂t⟩ := hreg₂ t
      have hA₂ : IsValueAt H₂ t (P₂.value t) := ⟨P₂, hP₂, hP₂t, rfl⟩
      have hA₃ : IsValueAt H₃ t (P₃.value t) := ⟨P₃, hP₃, hP₃t, rfl⟩
      have him := hImage t hsept hat _ _ hA₂ hA₃
      have hr := le_antisymm (range_le_of_inducedFunctionRange_subset him.le)
        (range_le_of_inducedFunctionRange_subset him.ge)
      rw [hEimage t _ hA₂, hr]
      change LinearMap.range (P₃.num t).1 = LinearMap.range ((P₃.den t)⁻¹ • (P₃.num t).1)
      exact (LinearMap.range_smul _ _ (inv_ne_zero hP₃t)).symm
    exact hQuot c m n k π hπdisc x J hJ σ u s hb P₃ P₅ hP₃s hP₅s E j hj hE hsurj ⟨U, hU⟩
      (fun V hV => hC c _ _ π' hπ' (w * u) σ (Fin m) θ' P₃ V P₅ hP₃ hV hP₅)
  constructor
  · obtain ⟨Q, ⟨V, hV, hQV⟩, hQs⟩ := hQuotReg E₀ j₀ hj₀ hE₀ hE₀image
    exact restrictedHolomorphicAt_of_composition_through_embedding_discrete
      hC hρ w σ hθ hreg₂ E₀ j₀ hj₀ hE₀ hE₀image hR hV hQV hQs
  · rintro E ⟨j, hj⟩ hE hImage
    exact hQuotReg E j hj hE hImage

/-- The two point holomorphy assertions at distinct effective imaginary parts
hold over both archimedean fields. -/
def DiscreteSeriesPointOffRealHolomorphyStatement : Prop :=
  DiscreteSeriesPointOffRealHolomorphyFor ℝ realParameterSystem realBlockComplexExponent ∧
    DiscreteSeriesPointOffRealHolomorphyFor ℂ complexParameterSystem ComplexCharacterData.exponent

theorem discreteSeriesPointOffRealHolomorphy : DiscreteSeriesPointOffRealHolomorphyStatement := by
  constructor
  · refine discreteSeriesPointOffRealHolomorphyFor_of_images discreteSeriesPointOffRealImage.1
      (discreteSeriesRestrictedCocycle_of_normalized realDiscreteSeriesNormalizedCocycle)
      realDiscreteSeriesStrictStripRegularity ?_ realDiscreteSeriesSegmentRealization
      discreteSeriesQuotientRegularityViaImages.1
    intro a N B π hπ σ s hs
    exact realDiscreteInversionHolomorphy a N B π hπ σ s fun p hp =>
      lt_of_lt_of_le (show (-1 : ℝ) < 0 by norm_num) (hs p hp)
  · refine discreteSeriesPointOffRealHolomorphyFor_of_images discreteSeriesPointOffRealImage.2
      complexDiscreteSeriesRestrictedCocycle complexDiscreteSeriesStrictStripRegularity ?_
      complexDiscreteSeriesSegmentRealization discreteSeriesQuotientRegularityViaImages.2
    intro a N B π hπ σ s hs
    exact discreteSeriesInversionHalfPlane.1 a N B π hπ σ s fun p hp =>
      lt_of_lt_of_le (show (-1 : ℝ) < 0 by norm_num) (hs p hp)

end Langlands.NormalizedIntertwining.Archimedean
