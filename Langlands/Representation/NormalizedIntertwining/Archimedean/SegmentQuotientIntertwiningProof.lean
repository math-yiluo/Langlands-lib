import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntegralCompared
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwiningFromIntegral

/-! # The pointwise comparison of the normalized operators for segment quotients -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean LeviTensor Stages

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem segmentQuotientInputs_of_strict {F : Type} [RCLike F] [MeasurableSpace F]
    [BorelSpace F] (S : ParameterSystem F) (hL : StrictLanglandsQuotientImageFor F S)
    (hε : ∀ (c : Fˣ) xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hPairL : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hPairE : ∀ (c : Fˣ) (xs xs' ys ys' : List S.Param), xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys c z = S.pairEpsilon xs' ys' c z)
    (hperm : ∀ {d : ℕ} (b : Block F d), b.IsIrreducibleAdmissible →
      (∃ t : ℝ, IsDiscreteSeriesBlock S b t) →
      ∀ ds es, S.IsParameter b ds → S.IsParameter b es → ds.Perm es)
    (κ : ∀ d : ℕ, CompactFactor F d) :
    DiscreteSeriesSegmentRealizationFor F S ∧ SegmentQuotientIntegralComparisonFor F S := by
  refine ⟨?_, segmentQuotientIntegralComparisonFor_of_strict S hL hε hPairL hPairE hperm κ⟩
  intro c m n k π hπ x J hJ w'
  let off (i : Fin m) : ℂ := ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
  refine segmentRealization_of_perm_offset S c (hε c) hPairL (hPairE c) n k π
    (fun i => hperm (π i) (hπ i).1 (hπ i).2) off J (fun i => ?_) w'
  refine (discreteSeriesInnerQuotientFor_of_strict hL).exists_normalizedValue_isIsomorphicToRange
    c n k π hπ x J hJ i _ ?_
  intro j
  dsimp only [off]
  rw [← Complex.ofReal_add]
  congr 1
  dsimp [segmentQuotientOffsets]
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

/-- The pointwise identity of Mœglin–Waldspurger, §I.10, for the real and
complex segment quotient operators. -/
theorem segmentQuotientIntertwiningAtPoint : SegmentQuotientIntertwiningAtPointStatement := by
  obtain ⟨hReal, hRealIntegral⟩ := segmentQuotientInputs_of_strict realParameterSystem
    strictLanglandsQuotientImage.1 realPairEpsilon_differentiable
    (fun _ _ _ _ hx hy => realPairLFactor_perm hx hy)
    (fun c _ _ _ _ hx hy z => realPairEpsilon_perm hx hy c _
      (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr c.ne_zero)) z)
    realLanglandsParameter_perm_of_discreteSeries realCompactFactor
  obtain ⟨hComplex, hComplexIntegral⟩ := segmentQuotientInputs_of_strict complexParameterSystem
    strictLanglandsQuotientImage.2 complexPairEpsilon_differentiable
    (fun _ _ _ _ hx hy => complexPairLFactor_perm hx hy)
    (fun c _ _ _ _ hx hy z => complexPairEpsilon_perm hx hy c _ (nnnorm_pos.mpr c.ne_zero) z)
    (fun _ hb _ _ _ hd he => complexLanglandsParameter_perm hb hd he) complexCompactFactor
  exact segmentQuotientIntertwiningAtPointFromIntegral
    ⟨hReal, hComplex⟩ ⟨hRealIntegral, hComplexIntegral⟩ realLanglandsQuotientUnique

end Langlands.NormalizedIntertwining.Archimedean
