import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentRealizationReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientLanglandsImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters

/-!
# Realization from the Langlands quotient-image theorem
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem discreteSeriesSegmentRealizationFor_of
    (hL : LanglandsQuotientImageFor F S)
    (hε : ∀ c xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hPairL : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hPairE : ∀ (c : Fˣ) (xs xs' ys ys' : List S.Param), xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys c z = S.pairEpsilon xs' ys' c z)
    (hperm : ∀ {d : ℕ} (b : Block F d), b.IsIrreducibleAdmissible →
      (∃ t : ℝ, IsDiscreteSeriesBlock S b t) →
      ∀ ds es, S.IsParameter b ds → S.IsParameter b es → ds.Perm es) :
    DiscreteSeriesSegmentRealizationFor F S := by
  intro c m n k π hπ x J hJ w'
  let off : Fin m → ℂ := fun i => ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
  refine segmentRealization_of_perm_offset S c (hε c) hPairL (hPairE c) n k π
    (fun i => hperm (π i) (hπ i).1 (hπ i).2) off J (fun i => ?_) w'
  refine exists_normalizedValue_isIsomorphicToRange_of_isSegmentQuotient S hL c
    (n i).succ_pos rfl (π i) (hπ i) (J i) (x i) (hJ i) _ fun j => ?_
  dsimp only [off]
  rw [← Complex.ofReal_add]
  congr 1
  ring

private theorem realLanglandsParameter_perm_of_discreteSeries {d : ℕ} (b : Block ℝ d)
    (hb : b.IsIrreducibleAdmissible) (hd : ∃ t, IsDiscreteSeriesBlock realParameterSystem b t)
    (ds es : List realParameterSystem.Param)
    (hds : realParameterSystem.IsParameter b ds) (hes : realParameterSystem.IsParameter b es) :
    ds.Perm es := by
  obtain ⟨_, p, hp, hp₀, -⟩ := hd
  have htemp (y : realParameterSystem.Param) (hy : y ∈ [p]) : realBlockExponent y = 0 := by
    rw [List.mem_singleton] at hy
    exact hy.symm ▸ hp₀.1
  exact (realLanglandsParameter_perm_of_tempered hb hp hds htemp).symm.trans
    (realLanglandsParameter_perm_of_tempered hb hp hes htemp)

/-- Inducing the blockwise images of the normalized reversals realizes the segment family.
This is the reduction from the Langlands quotient-image assertion; the reduction from
tempered holomorphy is `discreteSeriesSegmentRealizationReduction`. -/
theorem discreteSeriesSegmentRealization_of_langlandsQuotientImage :
    DiscreteSeriesSegmentRealizationReduction := by
  intro hL
  exact ⟨discreteSeriesSegmentRealizationFor_of hL.1 realPairEpsilon_differentiable
      (fun _ _ _ _ hx hy => realPairLFactor_perm hx hy)
      (fun c _ _ _ _ hx hy z => realPairEpsilon_perm hx hy c _
        (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr c.ne_zero)) z)
      realLanglandsParameter_perm_of_discreteSeries,
    discreteSeriesSegmentRealizationFor_of hL.2 complexPairEpsilon_differentiable
      (fun _ _ _ _ hx hy => complexPairLFactor_perm hx hy)
      (fun c _ _ _ _ hx hy z => complexPairEpsilon_perm hx hy c _ (nnnorm_pos.mpr c.ne_zero) z)
      (fun _ hb _ _ _ hd he => complexLanglandsParameter_perm hb hd he)⟩

end Langlands.NormalizedIntertwining.Archimedean
