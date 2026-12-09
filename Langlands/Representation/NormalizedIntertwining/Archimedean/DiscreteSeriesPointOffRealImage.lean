import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesOffRealRegularity
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointImageBase
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointImageCocycle
import Langlands.Representation.NormalizedIntertwining.GenericSegmentRangeKeys

/-! # The reversal image at distinct effective imaginary parts -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open private exists_permutedValue_congr from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointImageBase

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The images of the reversal and the shuffled reversal agree when the fine source
is in the strict strip and the effective segment imaginary parts are distinct. -/
def DiscreteSeriesPointOffRealImageFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) (e : S.Param → ℂ) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)) (d : Fin m → S.Param),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ S.IsParameter (π i) [d i] ∧ S.IsDiscrete (d i)) →
    ∀ (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (κ : Type) [Fintype κ]
      (μ : (κ → ℂ) → Fin m → ℂ),
    Differentiable ℂ μ → ∀ s : κ → ℂ,
    let B := segmentShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := B) u⁻¹ (segmentBlocks k π)
    let θ' := fun t => permutedParameter (B := B) u⁻¹ (segmentParameter k (μ t))
    let C := permutedShape (permutedShape B u⁻¹) u
    let ρ := permutedBlocks (B := permutedShape B u⁻¹) u π'
    let θ := fun t => permutedParameter (B := permutedShape B u⁻¹) u (θ' t)
    Function.Injective (fun i => (μ s i + e (d i)).im) →
    (∀ i j, i < j → -1 < (θ' s i - θ' s j).re) →
    ∀ A₂ A₃,
      IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation S c (B := C) w ρ) θ) s A₂ →
      IsValueAt (IsRestrictedPresentation
        (IsNormalizedPresentation S c (B := permutedShape B u⁻¹) (w * u) π') θ') s A₃ →
      inducedFunctionRange A₂ = inducedFunctionRange A₃

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F} {e : S.Param → ℂ}

private theorem segmentParameter_gap_of_same_segment {m : ℕ} (k : Fin m → ℕ) (μ : Fin m → ℂ)
    {i j : Fin (∑ l, (k l + 1))} (hij : i < j)
    (hseg : ((segmentPosition k).symm i).1 = ((segmentPosition k).symm j).1) :
    0 ≤ (segmentParameter k μ i - segmentParameter k μ j).re := by
  have hpos := (Langlands.NormalizedIntertwining.segmentPosition_symm_lt_iff k i j).mp hij
  rcases hpos with h | ⟨_, h⟩
  · exact (ne_of_lt h hseg).elim
  have hpos' : (((segmentPosition k).symm i).2.val : ℝ) ≤
      (((segmentPosition k).symm j).2.val : ℝ) := by exact_mod_cast h.le
  simp only [segmentParameter, Complex.sub_re, Complex.add_re, Complex.ofReal_re, hseg]
  linarith

private theorem restricted_regular_of_offReal (hOff : DiscreteSeriesOffRealRegularityFor F S e)
    {c : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B} {d : Fin B.length → S.Param}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ S.IsParameter (π i) [d i] ∧ S.IsDiscrete (d i))
    (u : Equiv.Perm (Fin B.length)) {κ : Type} [Fintype κ] {θ : (κ → ℂ) → Fin B.length → ℂ}
    (hθ : Differentiable ℂ θ) (s : κ → ℂ)
    (h : ∀ ij ∈ permutationInversions B.length u,
      -1 < (θ s ij.1 - θ s ij.2).re ∨
        (θ s ij.1 + e (d ij.1)).im ≠ (θ s ij.2 + e (d ij.2)).im) :
    IsHolomorphicAt (IsRestrictedPresentation (IsNormalizedPresentation S c u π) θ) s := by
  obtain ⟨P, hP, hPs⟩ := hOff c N B π d hπ u (θ s) h
  obtain ⟨Q, hQ, hQs, _⟩ :=
    exists_restricted_regular (IsNormalizedPresentation S c u π) θ hθ P hP s hPs
  exact ⟨Q, hQ, hQs⟩

set_option maxHeartbeats 3200000 in
/-- Apply the restricted cocycle in both directions. The inverse shuffle is
regular by the descending order within a segment and the imaginary separation
between segments. -/
theorem discreteSeriesPointOffRealImageFor_of_cocycle
    (hOff : DiscreteSeriesOffRealRegularityFor F S e) (hC : DiscreteSeriesRestrictedCocycleFor F S) :
    DiscreteSeriesPointOffRealImageFor F S e := by
  intro c m n k π d hπ u κ _ μ hμ s B w π' θ' C ρ θ hsep ha A₂ A₃ h₂ h₃
  let seg (i : Fin B.length) := ((segmentPosition k).symm i).1
  let d' (i : Fin B.length) := d (seg (u i))
  let D (i : Fin B.length) := d (seg i)
  have hπ' j : (π' j).IsIrreducibleAdmissible ∧ S.IsParameter (π' j) [d' j] ∧ S.IsDiscrete (d' j) :=
    hπ (seg (u j))
  have hρ j : (ρ j).IsIrreducibleAdmissible ∧ S.IsParameter (ρ j) [D j] ∧ S.IsDiscrete (D j) := by
    change Fin (∑ l, (k l + 1)) at j
    change (π (seg (u (u⁻¹ j)))).IsIrreducibleAdmissible ∧
      S.IsParameter (π (seg (u (u⁻¹ j)))) [d (seg j)] ∧ S.IsDiscrete (d (seg j))
    rw [show u (u⁻¹ j) = j from u.apply_symm_apply j]
    exact hπ (seg j)
  have hθ' : Differentiable ℂ θ' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [θ', permutedParameter, segmentParameter]
    exact (differentiable_const _).add (differentiable_pi.1 hμ _)
  have hθ : Differentiable ℂ θ :=
    differentiable_pi.2 fun j => differentiable_pi.1 hθ' (u⁻¹ j)
  have hparam (t : κ → ℂ) (j : Fin (∑ l, (k l + 1))) :
      θ t j = segmentParameter k (μ t) j :=
    congrArg (segmentParameter k (μ t)) (u.apply_symm_apply j)
  have hforward := restricted_regular_of_offReal (c := c) hOff hπ' u hθ' s fun p hp =>
    Or.inl (ha _ _ ((mem_permutationInversions_iff _ _ _).mp hp).1)
  have hinverse := restricted_regular_of_offReal (c := c) hOff hρ u⁻¹ hθ s (by
    intro p hp
    change Fin (∑ l, (k l + 1)) × Fin (∑ l, (k l + 1)) at p
    have hpos := ((mem_permutationInversions_iff _ _ _).mp hp).1
    by_cases hseg : seg p.1 = seg p.2
    · left
      rw [hparam, hparam]
      exact lt_of_lt_of_le (by norm_num) (segmentParameter_gap_of_same_segment k (μ s) hpos hseg)
    · right
      rw [hparam, hparam]
      simpa only [D, seg, segmentParameter, Complex.add_im, Complex.ofReal_im, zero_add] using
        (fun h => hseg (hsep h) : (μ s (seg p.1) + e (d (seg p.1))).im ≠
          (μ s (seg p.2) + e (d (seg p.2))).im))
  have hRange₃ := range_le_of_restrictedCocycleAt
    (hC c _ _ π' (fun j => ⟨(hπ' j).1, _, d' j, (hπ' j).2.1, (hπ' j).2.2, rfl⟩) u w)
    θ' s hforward h₂ h₃
  have hsource : u⁻¹ = u⁻¹ * (u * u⁻¹) := by simp
  obtain ⟨A₃', h₃', hImage₃⟩ := exists_permutedValue_congr (π := segmentBlocks k π)
    u⁻¹ (u⁻¹ * (u * u⁻¹)) (w * u) (w * u) hsource rfl
    (fun t => segmentParameter k (μ t)) s h₃
  have hprod : w = (w * u) * u⁻¹ := by simp [mul_assoc]
  obtain ⟨A₂', h₂', hImage₂⟩ := exists_permutedValue_congr (π := segmentBlocks k π)
    (u * u⁻¹) (u * u⁻¹) w ((w * u) * u⁻¹) rfl hprod
    (fun t => segmentParameter k (μ t)) s h₂
  have hRange₂ := range_le_of_restrictedCocycleAt
    (hC c _ _ ρ (fun j => ⟨(hρ j).1, _, D j, (hρ j).2.1, (hρ j).2.2, rfl⟩) u⁻¹ (w * u))
    θ s hinverse h₃' h₂'
  apply Set.Subset.antisymm
  · intro v hv
    obtain ⟨f, rfl⟩ : v ∈ inducedFunctionRange A₂' := hImage₂.symm ▸ hv
    obtain ⟨g, hg⟩ := hRange₂ ⟨f, rfl⟩
    exact hImage₃ ▸ (show (A₂'.1 f : GeneralLinear _ F → ℂ) ∈ inducedFunctionRange A₃' from
      ⟨g, congrArg Subtype.val hg⟩)
  · rintro _ ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := hRange₃ ⟨f, rfl⟩
    exact ⟨g, congrArg Subtype.val hg⟩

/-- Equality of the images off the real resonance hyperplanes over both fields. -/
def DiscreteSeriesPointOffRealImageStatement : Prop :=
  DiscreteSeriesPointOffRealImageFor ℝ realParameterSystem realBlockComplexExponent ∧
    DiscreteSeriesPointOffRealImageFor ℂ complexParameterSystem ComplexCharacterData.exponent

theorem discreteSeriesPointOffRealImage : DiscreteSeriesPointOffRealImageStatement :=
  ⟨discreteSeriesPointOffRealImageFor_of_cocycle discreteSeriesOffRealRegularity.1
      (discreteSeriesRestrictedCocycle_of_normalized realDiscreteSeriesNormalizedCocycle),
    discreteSeriesPointOffRealImageFor_of_cocycle discreteSeriesOffRealRegularity.2
      complexDiscreteSeriesRestrictedCocycle⟩

end Langlands.NormalizedIntertwining.Archimedean
