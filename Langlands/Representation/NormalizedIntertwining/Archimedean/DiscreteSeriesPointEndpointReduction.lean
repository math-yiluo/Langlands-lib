import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCenterStripRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointOrderedReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRestrictedValue
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycleProof

/-! # Reduction of the discrete-series point assertions to endpoint-pair irreducibility -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open private reversalInversions_nonnegative from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointDominanceRange
open private exists_normalizedValue_relabel from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentSegmentExchange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem normalizedValue_of_restrictedValueOfNonnegativeInversions
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hV : DiscreteSeriesRestrictedValueFor F S)
    {N : ℕ} {B : BlockShape N} {a : Fˣ} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    {w : Equiv.Perm (Fin B.length)} {ι : Type} [Fintype ι]
    {θ : (ι → ℂ) → Fin B.length → ℂ} (hθ : Differentiable ℂ θ) (s : ι → ℂ)
    (hs : ∀ p ∈ permutationInversions B.length w, 0 ≤ (θ s p.1 - θ s p.2).re)
    {A : InducedMap π (θ s) (permutedBlocks w π) (permutedParameter w (θ s))}
    (hA : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation S a w π) θ) s A) :
    IsNormalizedValue S a w π (θ s) A := by
  obtain ⟨P, hP, hPs⟩ := hH a N B π hπ w (θ s) fun p hp =>
    lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (hs p hp)
  obtain ⟨Q, hQ, hQs, hAQ⟩ := hA
  exact ⟨P, hP, hPs, hAQ.trans (hV a N B π hπ w ι θ P Q hθ hP hQ s hPs hQs)⟩

set_option maxHeartbeats 5500000 in
private theorem orderedImageInclusion_of_endpointPairs
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hC : RestrictedCocycleFor F S) (hV : DiscreteSeriesRestrictedValueFor F S)
    (hRange : DiscreteSeriesCenterStripRangeFor F S)
    (hI : DiscreteSeriesEndpointPairIrreducibilityFor F S) :
    DiscreteSeriesSegmentImageInclusionFor F S (fun _ z => Antitone fun j => (z j).re) := by
  intro a m
  cases m with
  | zero =>
    intro n k π hπ x J hJ u s μ B w π' lam' B₂ ρ lam H₂ H₃ hOrder hCenter A₂ A₃ h₂ h₃
    have hD : DiscreteSeriesStrictStripRegularityFor F S := by
      intro c N C δ hδ p t ht
      exact hH c N C δ hδ p t fun q hq => ht q.1 q.2 ((mem_permutationInversions_iff _ _ _).mp hq).1
    exact discreteSeries_segmentImageBaseCases hC hD a 0 n k π hπ x u s hOrder hCenter
      (Or.inl (by omega)) A₂ A₃ h₂ h₃
  | succ m =>
    intro n k π hπ x J hJ u s μ B w π' lam' B₂ ρ lam H₂ H₃ hOrder hCenter A₂ A₃ h₂ h₃
    have hπ' (j : Fin B.length) :
        (π' j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (π' j) y :=
      hπ ((segmentPosition k).symm (u j)).1
    have hρ (j : Fin B₂.length) :
        (ρ j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (ρ j) y := hπ' (u⁻¹ j)
    have hLam' : Differentiable ℂ lam' := by
      refine differentiable_pi.2 fun j => ?_
      simp only [lam', permutedParameter, segmentParameter, μ]
      fun_prop
    have hLam : Differentiable ℂ lam := differentiable_pi.2 fun j => differentiable_pi.1 hLam' (u⁻¹ j)
    have hRestore (j : Fin B₂.length) : lam s j = segmentParameter k (μ s) j :=
      congrArg (segmentParameter k (μ s)) (u.apply_symm_apply j)
    have h₂norm := normalizedValue_of_restrictedValueOfNonnegativeInversions hH hV hρ hLam s
      (fun p hp => by
        rw [hRestore p.1, hRestore p.2]
        exact reversalInversions_nonnegative k (μ s) p hp) h₂
    have h₃norm := normalizedValue_of_restrictedValueOfNonnegativeInversions hH hV hπ' hLam' s
      (fun p hp => by
        rw [Complex.sub_re]
        exact sub_nonneg.mpr (hOrder ((mem_permutationInversions_iff _ _ _).mp hp).1.le)) h₃
    have hB : B = B₂ := Stages.permutedShape_permutedShape_inv B u
    have hBlocks : HEq (segmentBlocks k π) ρ :=
      Stages.permutedBlocks_permutedBlocks_inv_heq (segmentBlocks k π) u
    have hParam : HEq (segmentParameter k (μ s)) (lam s) := heq_of_eq (funext fun j => (hRestore j).symm)
    obtain ⟨D, hD, hDRange⟩ := exists_normalizedValue_relabel
      (B := B₂) (B' := B) (π := ρ) (π' := segmentBlocks k π)
      (t := lam s) (t' := segmentParameter k (μ s)) (w := w) (w' := w)
      hB hBlocks hParam HEq.rfl h₂norm
    have hEq := hRange hI m a n k π (μ s) hπ hCenter u hOrder A₃ D h₃norm hD
    rw [← hDRange, hEq]

/-- The two endpoint-pair irreducibility criteria imply the discrete-series
segment diagram at a point. -/
def DiscreteSeriesPointEndpointReductionStatement : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor ℝ realParameterSystem →
  DiscreteSeriesEndpointPairIrreducibilityFor ℂ complexParameterSystem →
  DiscreteSeriesSegmentDiagramAtPointStatement

theorem discreteSeriesPointEndpointReduction : DiscreteSeriesPointEndpointReductionStatement := by
  intro hReal hComplex
  exact discreteSeriesPointOrderedReduction
    (orderedImageInclusion_of_endpointPairs realDiscreteInversionHolomorphy
      restrictedCocycle.1 discreteSeriesRestrictedValue.1 discreteSeriesCenterStripRange.1 hReal)
    (orderedImageInclusion_of_endpointPairs discreteSeriesInversionHalfPlane.1
      restrictedCocycle.2 discreteSeriesRestrictedValue.2 discreteSeriesCenterStripRange.2 hComplex)

end Langlands.NormalizedIntertwining.Archimedean
