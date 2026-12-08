import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedQuotientImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentImageReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.StrictLanglandsQuotientImage

/-!
# Factoring each inner reversal through the segment quotient

The maximal kernel assertion for reversal in the Langlands order gives
an embedding of the given segment quotient into the reversed induction.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {m : ℕ}

/-- Real exponents of the standard induction with lowest exponent `x i`. -/
abbrev segmentQuotientOffsets (k : Fin m → ℕ) (x : Fin m → ℝ)
    (i : Fin m) (j : Fin (k i + 1)) : ℝ :=
  x i + k i - (j : ℕ)

/-- The coarse refinement with the fine ordering reversed within every block. -/
abbrev reversedSegmentRefinement (n k : Fin m → ℕ) : BlockRefinement (segmentBlockShape n k) :=
  fun i => permutedShape (segmentRefinement n k i) Fin.revPerm

/-- The inducing blocks in the reversed coarse refinement. -/
abbrev reversedSegmentInnerData (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)) (i : Fin m) :
    Blocks F (reversedSegmentRefinement n k i) :=
  permutedBlocks Fin.revPerm (segmentInnerData n k π i)

/-- Reverse the offsets within each segment. -/
abbrev reversedSegmentOffsets (k : Fin m → ℕ) (v : ∀ i, Fin (k i + 1) → ℝ)
    (i : Fin m) (j : Fin (k i + 1)) : ℝ :=
  v i (Fin.revPerm.symm j)

set_option maxHeartbeats 2400000 in
/-- The regular inner reversal factors through the specified irreducible
segment quotient by an injection. -/
def DiscreteSeriesInnerQuotientFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    let v := segmentQuotientOffsets k x
    ∀ i : Fin m, ∃ (P : SegmentInnerReversalPresentation n k π i)
      (q : RefinementToBlockMap (S := segmentRefinement n k) (segmentInnerData n k π) v J i)
      (T : BlockToRefinementMap (S := reversedSegmentRefinement n k) J (reversedSegmentInnerData n k π)
        (reversedSegmentOffsets k v) i),
      IsNormalizedPresentation (B := segmentRefinement n k i)
        S a Fin.revPerm (segmentInnerData n k π i) P ∧
      P.IsRegularAt (fun j => (v i j : ℂ)) ∧ Function.Surjective q.val ∧ Function.Injective T.val ∧
      (P.value (fun j => (v i j : ℂ))).val = T.val.comp q.val

/-- The Langlands quotient image assertion gives the inner reversal factorization. -/
def DiscreteSeriesInnerQuotientStatement : Prop :=
  ∀ (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F),
    LanglandsQuotientImageFor F S → DiscreteSeriesInnerQuotientFor F S

set_option maxHeartbeats 3800000 in
/-- The strictly decreasing segment offsets suffice for the inner reversal factorization. -/
theorem discreteSeriesInnerQuotientFor_of_strict [MeasurableSpace F] {S : ParameterSystem F}
    (hL : StrictLanglandsQuotientImageFor F S) : DiscreteSeriesInnerQuotientFor F S := by
  intro a m n k π hπ x J hJ v i
  let R := segmentRefinement n k i
  let δ := segmentInnerData n k π i
  let t (j : Fin (k i + 1)) := (v i j : ℂ)
  have ht : StrictAnti (fun j => (t j).re) := by
    intro p q hpq
    have h : (p.val : ℝ) < (q.val : ℝ) := by exact_mod_cast hpq
    change (↑(v i q) : ℂ).re < (↑(v i p) : ℂ).re
    simp only [Complex.ofReal_re, v, segmentQuotientOffsets]
    exact sub_lt_sub_left h _
  obtain ⟨⟨P, hP, hPreg⟩, hImage⟩ := hL a _ R δ (fun _ => hπ i) t ht
  let A := P.value t
  have hMax := hImage A ⟨P, hP, hPreg, rfl⟩
  obtain ⟨q, hq, hqs⟩ := (hJ i).2
  have hqProper : LinearMap.ker q ≠ ⊤ := by
    let _ : Nontrivial (J i).KFinite := (hJ i).1.1.1
    obtain ⟨y, hy⟩ := exists_ne (0 : (J i).KFinite)
    obtain ⟨f, hf⟩ := hqs y
    intro h
    rw [LinearMap.ker_eq_top.mp h, LinearMap.zero_apply] at hf
    exact hy hf.symm
  obtain ⟨hqK, hqL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hq
  have hSub := hMax.2.2 (LinearMap.ker q) (isGKSubmodule_ker_of_intertwine hqK hqL) hqProper
  let e := ((LinearMap.ker q).liftQ A.val hSub).comp (q.quotKerEquivOfSurjective hqs).symm.toLinearMap
  have he (f : inducedKFinite δ t) : e (q f) = A.val f := by
    change (LinearMap.ker q).liftQ A.val hSub ((q.quotKerEquivOfSurjective hqs).symm (q f)) = A.val f
    erw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  obtain ⟨hAK, hAL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp A.property
  have heGK : e ∈ HarishChandraPair.coefficientIntertwiners (J i).gkRep (J i).gkLie
      (inducedRep (permutedBlocks Fin.revPerm δ) (permutedParameter (B := R) Fin.revPerm t))
      (inducedLie (permutedBlocks Fin.revPerm δ) (permutedParameter (B := R) Fin.revPerm t)) := by
    rw [HarishChandraPair.mem_coefficientIntertwiners]
    constructor
    · intro k y
      obtain ⟨f, rfl⟩ := hqs y
      rw [← hqK, he, he]
      exact hAK k f
    · intro X y
      obtain ⟨f, rfl⟩ := hqs y
      rw [← hqL, he, he]
      exact hAL X f
  have heNonzero : e ≠ 0 := by
    intro h
    apply hMax.2.1
    refine LinearMap.ker_eq_top.mpr (LinearMap.ext fun f => ?_)
    calc
      A.val f = e (q f) := (he f).symm
      _ = 0 := by rw [h, LinearMap.zero_apply]
  exact ⟨P, ⟨q, hq⟩, ⟨e, heGK⟩, hP, hPreg, hqs,
    injective_of_isIrreducibleGKModule heGK (hJ i).1.1 heNonzero,
    LinearMap.ext fun f => (he f).symm⟩

theorem discreteSeriesInnerQuotient : DiscreteSeriesInnerQuotientStatement := by
  intro F _ _ S hL
  exact discreteSeriesInnerQuotientFor_of_strict fun a N B δ hδ s hs =>
    hL a N B δ hδ s hs.antitone

/-- The inner factorization identifies each segment quotient with the image of
the corresponding regular reversal value. -/
theorem DiscreteSeriesInnerQuotientFor.exists_normalizedValue_isIsomorphicToRange
    [MeasurableSpace F] {S : ParameterSystem F} (hL : DiscreteSeriesInnerQuotientFor F S)
    (a : Fˣ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t)
    (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i))
    (i : Fin m) (s : Fin (k i + 1) → ℂ)
    (hs : ∀ j, s j = (segmentQuotientOffsets k x i j : ℂ)) :
    ∃ A, IsNormalizedValue S a (B := segmentRefinement n k i)
        Fin.revPerm (segmentInnerData n k π i) s A ∧
      IsIsomorphicToRange (J i).gkRep (J i).gkLie
        (inducedRep (reversedSegmentInnerData n k π i) (permutedParameter Fin.revPerm s))
        (inducedLie (reversedSegmentInnerData n k π i) (permutedParameter Fin.revPerm s)) A.val := by
  obtain rfl : s = fun j => (segmentQuotientOffsets k x i j : ℂ) := funext hs
  obtain ⟨P, q, T, hP, hReg, hq, hT, hfac⟩ := hL a m n k π hπ x J hJ i
  exact ⟨P.value _, ⟨P, hP, hReg, rfl⟩, T.val, T.property, hT,
    (LinearMap.range_comp_of_range_eq_top T.val (LinearMap.range_eq_top.mpr hq)).symm.trans
      (congrArg LinearMap.range hfac.symm)⟩

end Langlands.NormalizedIntertwining.Archimedean
