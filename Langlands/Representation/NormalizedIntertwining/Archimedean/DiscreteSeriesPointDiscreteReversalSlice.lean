import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalNormalized
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInductionAdmissibility
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters

/-!
# Simultaneous reversal of discrete series segments

In the discrete series case the fine and inner normalized presentations
have the same singleton Langlands data at every position. The nonnegative
inversion differences place the normalizing numerator in its nonvanishing
region.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] [MeasurableSpace F]

set_option maxHeartbeats 2400000 in
/-- For a simultaneous reversal with decreasing real offsets, any normalized
full value acts on a coarse compact slice by the tensor of the normalized
inner values. -/
def DiscreteSeriesReversalSliceFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (v : ∀ i : Fin m, Fin (k i + 1) → ℝ), (∀ i, Antitone (v i)) →
    ∀ (s : Fin m → ℂ),
    let u : SegmentInnerParameters k := fun j => (v j.1 j.2 : ℂ)
    let t := segmentFineParameter n k s u
    ∀ (P : SegmentFullReversalPresentation n k π)
      (Q : ∀ i, SegmentInnerReversalPresentation n k π i),
      IsNormalizedPresentation (B := segmentShape n k) S a (segmentReversal k) (segmentBlocks k π) P →
      (∀ i, IsNormalizedPresentation (B := segmentRefinement n k i)
        S a Fin.revPerm (segmentInnerData n k π i) (Q i)) →
      P.IsRegularAt t →
      (∀ i, (Q i).IsRegularAt (innerParameter k u i)) →
      ∀ (f : inducedKFinite (segmentBlocks k π) t)
        (z : unitaryCompact F (∑ i, (k i + 1) * (n i + 1))),
        slice (segmentBlockShape n k) s ((P.value t).val f).val z.val =
          tensorOp (extendSegmentInnerReversal n k π (innerParameter k u)
            (fun i => (Q i).value (innerParameter k u i)))
            (slice (segmentBlockShape n k) s f.val z.val)

set_option maxHeartbeats 3200000 in
private theorem discreteSeriesReversalSliceFor_of_singletons (S : ParameterSystem F)
    (κ : ∀ N, CompactFactor F N) (hμ : ∀ a, SigmaFinite (S.selfDualMeasure a).measure)
    (hSing : ∀ {d : ℕ} (b : Block F d), b.IsIrreducibleAdmissible →
      (∃ t : ℝ, IsDiscreteSeriesBlock S b t) →
      ∃ δ : S.Param, S.exponentRe δ = 0 ∧ ∀ es, S.IsParameter b es → es = [δ])
    (hNum : ∀ {l : ℕ} (w : Equiv.Perm (Fin l)) (es : Fin l → List S.Param) (t : Fin l → ℂ),
      (∀ j δ, δ ∈ es j → S.exponentRe δ = 0) →
      (∀ ij ∈ permutationInversions l w, 0 ≤ (t ij.1 - t ij.2).re) →
      normalizingNumerator S w es t ≠ 0) : DiscreteSeriesReversalSliceFor F S := by
  intro a m n k π hπ v hv s u t P Q hPnorm hQ hPreg hQreg f z
  let _ : SigmaFinite (S.selfDualMeasure a).measure := hμ a
  let C := segmentBlockShape n k
  let R := segmentRefinement n k
  let w := segmentReversal k
  obtain ⟨d, P₀, hd, hP₀, hP⟩ := hPnorm
  choose dl Q₀ hdl hQ₀ hNorm using hQ
  choose δ hZero hList using fun i => hSing (π i) (hπ i).1 (hπ i).2
  let ds (i : Fin m) (_ : Fin (k i + 1)) : List S.Param := [δ i]
  have hdEq : d = segmentFineBlockParameters k ds := by
    funext j
    exact hList ((segmentPosition k).symm j).1 (d j) (hd j)
  have hdlEq (i : Fin m) : dl i = ds i := by
    funext j
    exact hList i (dl i j) (hdl i j)
  rw [hdEq] at hP
  have hQnorm (i : Fin m) (b : Fin (k i + 1) → ℂ) :
      (normalizingNumerator S Fin.revPerm (ds i) b * (Q₀ i).den b) • (Q i).num b =
        ((Q i).den b * normalizingDenominator S Fin.revPerm (ds i) a b) • (Q₀ i).num b := by
    have he := hNorm i b
    rw [hdlEq i] at he
    exact he
  have hθ (i : Fin m) (j : Fin (k i + 1)) : t (segmentPosition k ⟨i, j⟩) = s i + (v i j : ℂ) := by
    change (fun q : Σ l, Fin (k l + 1) => s q.1 + (v q.1 q.2 : ℂ))
      ((segmentPosition k).symm (segmentPosition k ⟨i, j⟩)) = _
    rw [Equiv.symm_apply_apply]
  have hα : normalizingNumerator S w (segmentFineBlockParameters k ds) t ≠ 0 := by
    apply hNum
    · intro j p hp
      change p ∈ [δ ((segmentPosition k).symm j).1] at hp
      obtain rfl := List.mem_singleton.mp hp
      exact hZero _
    · rintro ⟨j, j'⟩ hInv
      obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective j
      obtain ⟨⟨i', c'⟩, rfl⟩ := (segmentPosition k).surjective j'
      obtain ⟨rfl, hlt⟩ := (mem_segmentReversal_inversions_positions k i i' c c').mp hInv
      change 0 ≤ (t (segmentPosition k ⟨i, c⟩) - t (segmentPosition k ⟨i, c'⟩)).re
      rw [hθ, hθ, add_sub_add_left_eq_sub, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
      exact sub_nonneg.mpr (hv i (show c ≤ c' from (show c < c' from hlt).le))
  have hSlice : slice C s f.val z.val ∈ leviSpan
      (fun i => inducedKFinite (segmentInnerData n k π i) (innerParameter k u i)) :=
    groupedAdmissibleCompactSlices F _ C R (segmentInnerData n k π) s v
      (fun i => κ (C.size i)) (fun i _ => (hπ i).1.2) f z
  exact segmentReversalNormalizedSlice_of_matchingParameters F S a m n k π ds P P₀ Q Q₀
    hP₀ hQ₀ hP hQnorm s u hα hPreg hQreg f z hSlice

/-- Simultaneous discrete series reversal acts by the tensor of the inner
normalized values over `ℝ` and over `ℂ`. -/
def DiscreteSeriesReversalSliceStatement : Prop :=
  DiscreteSeriesReversalSliceFor ℝ realParameterSystem ∧
    DiscreteSeriesReversalSliceFor ℂ complexParameterSystem

theorem discreteSeriesReversalSlice : DiscreteSeriesReversalSliceStatement := by
  constructor
  · refine discreteSeriesReversalSliceFor_of_singletons realParameterSystem realCompactFactor
      (fun a => inferInstance) ?_ (fun w es t h => (realNormalizingFactors_ne_zero_of_tempered w es t h).1)
    intro d b hb h
    obtain ⟨_, δ, hδ, hUnitary, _⟩ := h
    refine ⟨δ, hUnitary.1, fun es he => ?_⟩
    apply List.perm_singleton.mp
    refine (realLanglandsParameter_perm_of_tempered hb hδ he (fun x hx => ?_)).symm
    obtain rfl := List.mem_singleton.mp hx
    exact hUnitary.1
  · refine discreteSeriesReversalSliceFor_of_singletons complexParameterSystem complexCompactFactor
      (fun a => inferInstance) ?_ (fun w es t h => (complexNormalizingFactors_ne_zero_of_tempered w es t h).1)
    intro d b hb h
    obtain ⟨_, δ, hδ, hUnitary, _⟩ := h
    exact ⟨δ, hUnitary, fun es he => List.perm_singleton.mp (complexLanglandsParameter_perm hb he hδ)⟩

end Langlands.NormalizedIntertwining.Archimedean
