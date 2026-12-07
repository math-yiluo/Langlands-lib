import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointDescent
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRegularLocus

/-!
# Reduction of the discrete-series point assertions

The strict strip gives regular fine-source presentations. Once the ordered
image inclusion is known, their images give the local surjectivity used in
the proof of regularity on the segment quotient.
-/

open scoped Topology

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Agreement, after clearing denominators, with the pullback of a presentation
through a family of induced intertwiners. -/
def IsPresentationThroughInducedMap {F : Type} [RCLike F] {N : ℕ}
    {B C D : BlockShape N} {π : Blocks F B} {ρ : Blocks F C} {δ : Blocks F D}
    {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ}
    {ψ : (ι → ℂ) → Fin C.length → ℂ} {η : (ι → ℂ) → Fin D.length → ℂ}
    (H : MeromorphicFamily ρ δ ψ η → Prop) (E : ∀ t, InducedMap π (θ t) ρ (ψ t))
    (Q : MeromorphicFamily π δ θ η) : Prop :=
  ∃ U, H U ∧ ∀ t f, U.den t • (Q.num t).1 f = Q.den t • (U.num t).1 ((E t).1 f)

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- The analytic implication in the point argument: two regular fine-source
presentations with the cocycle identity and local surjectivity onto the
segment image give a regular presentation on the coarse source. -/
def DiscreteSeriesQuotientRegularityViaImagesFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    ∀ (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ),
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let SJ := segmentBlockShape n k
    let w := segmentReversal k
    let B := permutedShape S₀ w'⁻¹
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' := fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₃ := permutedShape B (w * w')
    let ρ₃ := permutedBlocks (B := B) (w * w') π'
    let lam₃ := fun t => permutedParameter (B := B) (w * w') (lam' t)
    let ρ₅ := permutedBlocks (B := B) (σ * (w * w')) π'
    let lam₅ := fun t => permutedParameter (B := B) (σ * (w * w')) (lam' t)
    let H₆ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₃) σ ρ₃) lam₃
    (∀ (i : Fin m) (a b : Fin (k i + 1)), a < b →
      σ (segmentPosition k ⟨i, a⟩) < σ (segmentPosition k ⟨i, b⟩)) →
    ∀ (P₃ : MeromorphicFamily π' ρ₃ lam' lam₃) (P₅ : MeromorphicFamily π' ρ₅ lam' lam₅),
    P₃.IsRegularAt s → P₅.IsRegularAt s →
    ∀ (E : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) ρ₃ (lam₃ t))
      (e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃),
    (∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) →
    (∀ t, Function.Injective (E t).1) →
    (∀ᶠ t in 𝓝 s, LinearMap.range (P₃.num t).1 = LinearMap.range (E t).1) →
    (∃ U, H₆ U) →
    (∀ U, H₆ U → ∀ t,
      P₅.den t • (U.num t).1.comp (P₃.num t).1 = (P₃.den t * U.den t) • (P₅.num t).1) →
    IsHolomorphicAt (IsPresentationThroughInducedMap H₆ E) s

set_option maxHeartbeats 3200000 in
/-- The point assertions follow from the ordered-source image inclusion and
the analytic implication for the segment quotient. -/
theorem discreteSeriesSegmentDiagramAtPointFor_of_ordered_and_regularity
    (hC : RestrictedCocycleFor F S) (hD : DiscreteSeriesStrictStripRegularityFor F S)
    (hT : TemperedHolomorphyOnClosedCone S)
    (hDisc : ∀ z, S.IsDiscrete z → S.exponentRe z = 0)
    (hRealization : DiscreteSeriesSegmentRealizationFor F S)
    (hOrd : DiscreteSeriesSegmentImageInclusionFor F S (fun _ z => Antitone fun j => (z j).re))
    (hQuot : DiscreteSeriesQuotientRegularityViaImagesFor F S) :
    DiscreteSeriesSegmentDiagramAtPointFor F S := by
  intro c m n k π hπ x J hJ σ w' s μ S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₂ H₃ H₄ H₆ ha hb hc
  have hImage t := discreteSeries_segmentImageEq_of_ordered hC hD hOrd c m n k π hπ x J hJ w' t
  have hπ' j : (π' j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (π' j) y :=
    hπ ((segmentPosition k).symm (w' j)).1
  have hρ j : (ρ j).IsIrreducibleAdmissible := (hπ' (w'⁻¹ j)).1
  have hμ : Differentiable ℂ μ := by
    refine differentiable_pi.2 fun j => ?_
    simp only [μ]
    fun_prop
  have hlam' : Differentiable ℂ lam' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [lam', permutedParameter, segmentParameter, μ]
    fun_prop
  have hlam : Differentiable ℂ lam :=
    differentiable_pi.2 fun j => differentiable_pi.1 hlam' (w'⁻¹ j)
  have hTemp i : (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i) := by
    refine ⟨(hπ i).1, ?_⟩
    obtain ⟨_, z, hz, hd, _⟩ := (hπ i).2
    refine ⟨[z], hz, fun y hy => ?_⟩
    rw [List.mem_singleton] at hy
    exact hy.symm ▸ hDisc z hd
  obtain ⟨_, t, ⟨U, hU, _⟩, R, hR, _⟩ :=
    segmentDiagram_reversal_and_crossSegment_regularLocus hT c n k π hTemp x σ w' hb
  obtain ⟨hreg₂, E₀, ⟨e₀, he₀⟩, hE₀, hE₀image⟩ := hRealization c m n k π hπ x J hJ w'
  obtain ⟨P₃, hP₃, hP₃s⟩ := discreteSeries_restrictedHolomorphicAt (a := c)
    hD hπ' (w * w') hlam' s ha
  obtain ⟨P₅, hP₅, hP₅s⟩ := discreteSeries_restrictedHolomorphicAt (a := c)
    hD hπ' (σ * (w * w')) hlam' s ha
  have hQuotReg
      (E : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t))
      (e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃)
      (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
      (hE : ∀ t, Function.Injective (E t).1)
      (hEimage : ∀ t A, IsValueAt H₂ t A → LinearMap.range (E t).1 = LinearMap.range A.1) :
      IsHolomorphicAt (IsPresentationThroughInducedMap H₆ E) s := by
    have hP₃reg : ∀ᶠ t in 𝓝 s, P₃.IsRegularAt t :=
      (isOpen_ne_fun P₃.den_differentiable.continuous continuous_const).eventually_mem hP₃s
    have hsurj : ∀ᶠ t in 𝓝 s, LinearMap.range (P₃.num t).1 = LinearMap.range (E t).1 := by
      filter_upwards [eventually_mem_realDifferenceStrip hlam'.continuous ha,
        eventually_mem_realDifferenceStrip hμ.continuous hc, hP₃reg] with t hat hct hP₃t
      obtain ⟨P₂, hP₂, hP₂t⟩ := hreg₂ t
      have hA₂ : IsValueAt H₂ t (P₂.value t) := ⟨P₂, hP₂, hP₂t, rfl⟩
      have hA₃ : IsValueAt H₃ t (P₃.value t) := ⟨P₃, hP₃, hP₃t, rfl⟩
      have him := hImage t hat hct _ _ hA₂ hA₃
      have hr := le_antisymm (range_le_of_inducedFunctionRange_subset him.le)
        (range_le_of_inducedFunctionRange_subset him.ge)
      rw [hEimage t _ hA₂, hr]
      change LinearMap.range (P₃.num t).1 = LinearMap.range ((P₃.den t)⁻¹ • (P₃.num t).1)
      exact (LinearMap.range_smul _ _ (inv_ne_zero hP₃t)).symm
    exact hQuot c m n k π hπ x J hJ σ w' s hb P₃ P₅ hP₃s hP₅s E e he hE hsurj ⟨U, hU⟩
      (fun V hV => hC c _ _ π' (fun j => (hπ' j).1) (w * w') σ (Fin m) lam' P₃ V P₅ hP₃ hV hP₅)
  refine ⟨?_, ?_, ?_⟩
  · intro A₂ A₃ hA₂ hA₃
    have him := hImage s ha hc A₂ A₃ hA₂ hA₃
    constructor
    · intro f
      have hf : (A₃.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) ∈
          inducedFunctionRange A₃ := ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := him.ge hf
      exact ⟨g, hg⟩
    · intro g
      have hg : (A₂.1 g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) ∈
          inducedFunctionRange A₂ := ⟨g, rfl⟩
      obtain ⟨f, hf⟩ := him.le hg
      exact ⟨f, hf.symm⟩
  · obtain ⟨Q, ⟨V, hV, hQV⟩, hQs⟩ := hQuotReg E₀ e₀ he₀ hE₀ hE₀image
    exact restrictedHolomorphicAt_of_composition_through_embedding
      hC hρ w σ hlam hreg₂ E₀ e₀ he₀ hE₀ hE₀image hR hV hQV hQs
  · intro E hChart hE hEimage
    obtain ⟨e, he⟩ := hChart
    obtain ⟨Q, ⟨V, hV, hQV⟩, hQs⟩ := hQuotReg E e he hE hEimage
    exact ⟨Q, ⟨V, hV, fun t f => congrArg Subtype.val (hQV t f)⟩, hQs⟩

/-- The real and complex point assertions follow from the restricted cocycle,
the strip and closed-cone regularity results, the segment realization, the image
inclusion for an ordered source, and the analytic implication for the quotient. -/
def DiscreteSeriesSegmentDiagramAtPointReductionStatement : Prop :=
  RestrictedCocycleStatement →
  (DiscreteSeriesStrictStripRegularityFor ℝ realParameterSystem ∧
    DiscreteSeriesStrictStripRegularityFor ℂ complexParameterSystem) →
  (TemperedHolomorphyOnClosedCone realParameterSystem ∧
    TemperedHolomorphyOnClosedCone complexParameterSystem) →
  DiscreteSeriesSegmentRealizationStatement →
  (DiscreteSeriesSegmentImageInclusionFor ℝ realParameterSystem
      (fun _ z => Antitone fun j => (z j).re) ∧
    DiscreteSeriesSegmentImageInclusionFor ℂ complexParameterSystem
      (fun _ z => Antitone fun j => (z j).re)) →
  (DiscreteSeriesQuotientRegularityViaImagesFor ℝ realParameterSystem ∧
    DiscreteSeriesQuotientRegularityViaImagesFor ℂ complexParameterSystem) →
  DiscreteSeriesSegmentDiagramAtPointStatement

theorem discreteSeriesSegmentDiagramAtPointReduction :
    DiscreteSeriesSegmentDiagramAtPointReductionStatement := by
  intro hC hD hT hR hOrd hQuot
  exact ⟨discreteSeriesSegmentDiagramAtPointFor_of_ordered_and_regularity
      hC.1 hD.1 hT.1 (fun _ hx => hx.1) hR.1 hOrd.1 hQuot.1,
    discreteSeriesSegmentDiagramAtPointFor_of_ordered_and_regularity
      hC.2 hD.2 hT.2 (fun _ hx => hx) hR.2 hOrd.2 hQuot.2⟩

end Langlands.NormalizedIntertwining.Archimedean
