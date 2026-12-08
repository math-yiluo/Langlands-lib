import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesHermitianPairing
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientPairingFromReverseMap
import Langlands.Representation.NormalizedIntertwining.Archimedean.StrictLanglandsQuotientImage

/-!
# Hermitian duality of segment quotients

The strict order of the exponents in one segment gives a nonzero reversal
intertwiner. Its Hermitian transpose yields a pairing of the quotients of
the segment and its reflection.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear LeviTensor

set_option autoImplicit false

private theorem segmentQuotientHermitianDualFor_of_strictOrder
    {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}
    (κ : ∀ n, CompactFactor F n) (hKernel : ReverseInducedKernelFor F S)
    (hStrict : StrictLanglandsQuotientImageFor F S)
    (hPair : ∀ {d : ℕ} {δ : Block F d} {t : ℝ}, δ.IsIrreducibleAdmissible →
      IsDiscreteSeriesBlock S δ t → HasBlockHermitianPairing δ δ) :
    SegmentQuotientHermitianDualFor F S := by
  intro d hd δ hδ hDisc k n h a J J' hJ hJ'
  let B := repeatedShape k d hd h
  let π : Blocks F B := fun _ => δ
  let s (i : Fin B.length) : ℂ := ((a + (k : ℝ) - (i.val : ℝ) : ℝ) : ℂ)
  have hs : StrictAnti fun i => (s i).re := by
    intro i j hij
    simp only [s, Complex.ofReal_re]
    exact sub_lt_sub_left (Nat.cast_lt.mpr hij) _
  obtain ⟨⟨P, hP, hPreg⟩, hImage⟩ := hStrict 1 n B π (fun _ => ⟨hδ, hDisc⟩) s hs
  let A := P.value s
  have hA : A.1 ≠ 0 := fun hZero =>
    (hImage A ⟨P, hP, hPreg, rfl⟩).2.1 (LinearMap.ker_eq_top.mpr hZero)
  obtain ⟨t, ht⟩ := hDisc
  exact segmentQuotientPairing_of_reverseMap κ hKernel ⟨hδ, ⟨t, ht⟩⟩
    (hPair hδ ht) hJ hJ' A hA

/-- Invariant Hermitian duality of reflected segment quotients over both
archimedean fields. -/
theorem segmentQuotientHermitianDual : SegmentQuotientHermitianDualStatement :=
  ⟨segmentQuotientHermitianDualFor_of_strictOrder realCompactFactor reverseInducedKernel.1
      strictLanglandsQuotientImage.1 (fun hδ ht => realDiscreteSeries_hasSelfPairing hδ ht),
    segmentQuotientHermitianDualFor_of_strictOrder complexCompactFactor reverseInducedKernel.2
      strictLanglandsQuotientImage.2 (fun hδ ht => complexDiscreteSeries_hasSelfPairing hδ ht)⟩

end Langlands.NormalizedIntertwining.Archimedean
