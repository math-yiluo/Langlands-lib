import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentImageReductionProof

/-! # The discrete-series reversal image for values of the full family -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 1500000 in
/-- The image inclusion of MW §I.8 at a point, expressed for values of the full
normalized families. The auxiliary permutation on the reversed segments is the identity. -/
theorem discreteSeries_imageAtPoint_of_inputs (hD : DiscreteSeriesSegmentDiagramAtPointFor F S)
    (hE : SegmentQuotientExistenceFor F S) (a : Fˣ) {m : ℕ} (n k : Fin m → ℕ)
    (δ : ∀ i, Block F (n i + 1))
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (δ i) x)
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (x : Fin m → ℝ) (s : Fin m → ℂ) :
    let μ := fun (t : Fin m → ℂ) i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let B := segmentShape n k
    let δ' := permutedBlocks (B := B) w'⁻¹ (segmentBlocks k δ)
    let s' := fun t => permutedParameter (B := B) w'⁻¹ (segmentParameter k (μ t))
    let ρ := permutedBlocks (B := permutedShape B w'⁻¹) w' δ'
    let t₂ := fun t => permutedParameter (B := permutedShape B w'⁻¹) w' (s' t)
    let w := segmentReversal k
    (∀ i j, i < j → -1 < (s' s i - s' s j).re) →
    (∀ i j, i < j → -1 < (μ s i - μ s j).re) →
    ∀ A₂ A₃, IsNormalizedValue S a w ρ (t₂ s) A₂ →
      IsNormalizedValue S a (w * w') δ' (s' s) A₃ →
      LinearMap.range A₂.1 ≤ LinearMap.range A₃.1 := by
  intro μ B δ' s' ρ t₂ w ha hc A₂ A₃ h₂ h₃
  obtain ⟨J, hJ⟩ := Classical.skolem.mp fun i =>
    hE (n i + 1) (n i).succ_pos (δ i) (hδ i).1 (hδ i).2 (k i) (x i)
  have hs' : Differentiable ℂ s' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [s', μ, permutedParameter, segmentParameter]
    fun_prop
  have ht₂ : Differentiable ℂ t₂ := by
    refine differentiable_pi.2 fun j => ?_
    simp only [t₂, s', μ, permutedParameter, segmentParameter]
    fun_prop
  have hv₂ := isValueAt_restrictedPresentation (θ := id) (θ₀ := t₂) ht₂ h₂
  have hv₃ := isValueAt_restrictedPresentation (θ := id) (θ₀ := s') hs' h₃
  have hb (i : Fin m) (c d : Fin (k i + 1)) (h : c < d) :
      segmentPosition k ⟨i, c⟩ < segmentPosition k ⟨i, d⟩ :=
    (BlockShape.finSigmaFinEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, h⟩)
  have h := (hD a m n k δ hδ x J hJ 1 w' s ha hb hc).1 A₂ A₃ hv₂ hv₃
  intro y hy
  obtain ⟨g, rfl⟩ := hy
  obtain ⟨f, hf⟩ := h.2 g
  exact ⟨f, Subtype.ext hf.symm⟩

end Langlands.NormalizedIntertwining.Archimedean
