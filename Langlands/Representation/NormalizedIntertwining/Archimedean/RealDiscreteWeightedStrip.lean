import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteSeriesStripIrreducibilityProof

/-! # The real discrete-series strip with the discrete parameter difference -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean LeviTensor
open private datumExponent not_linked_of_abs_re_sub_lt_one from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteSeriesStripIrreducibilityProof

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def datumDiscreteParameter : MoeglinDatum → ℝ
  | .character _ _ => 0
  | .discrete p _ => (p : ℝ) / 2

private theorem noPositiveShift {p k : ℕ} {z w : ℂ} (hk : 0 < k)
    (h : |(z - w).re| < 1 + (p : ℝ) / 2)
    (he : z - w = (p : ℂ) / 2 + k ∨ w - z = (p : ℂ) / 2 + k) : False := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hl, hh⟩ := abs_lt.mp h
  rcases he with he | he <;>
    have hre := congrArg Complex.re he <;>
    simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re] at hl hh hre <;>
    linarith

private theorem not_linked_of_weighted_strip {a b : MoeglinDatum}
    (h : |(datumExponent a - datumExponent b).re| < 1 + |datumDiscreteParameter a - datumDiscreteParameter b|) :
    ¬ a.IsLinked b := by
  cases a with
  | character ε z =>
    cases b with
    | character ε' w =>
      exact not_linked_of_abs_re_sub_lt_one (by simpa [datumDiscreteParameter] using h)
    | discrete q w =>
      rintro ⟨k, hk, he⟩
      have hq : (0 : ℝ) ≤ (q : ℝ) / 2 := by positivity
      exact noPositiveShift hk
        (by simpa [datumExponent, datumDiscreteParameter, abs_of_nonneg hq] using h) he.symm
  | discrete p z =>
    cases b with
    | character ε w =>
      rintro ⟨k, hk, he⟩
      have hp : (0 : ℝ) ≤ (p : ℝ) / 2 := by positivity
      exact noPositiveShift hk
        (by simpa [datumExponent, datumDiscreteParameter, abs_of_nonneg hp] using h) he
    | discrete q w =>
      rintro ⟨k, hk, he⟩
      have hw : |(p : ℝ) / 2 - (q : ℝ) / 2| = (((p : ℤ) - q).natAbs : ℝ) / 2 := by
        rw [← sub_div, abs_div]
        simp [Nat.cast_natAbs, Int.cast_abs]
      exact noPositiveShift hk (by simpa [datumExponent, datumDiscreteParameter, hw] using h) he

private theorem exists_twisted_datum_with_parameter (x : RealBlock) (c : ℂ)
    (hx : IsRealUnitaryDiscreteBlock x) :
    ∃ d : MoeglinDatum,
      realBlockMoeglinData (RealComplexTwist.realBlockComplexTwist c x) = [d] ∧
        (datumExponent d).re = c.re ∧ datumDiscreteParameter d = realDiscreteParameter x := by
  cases x with
  | character d =>
    change d.exponent.re = 0 ∧ True at hx
    refine ⟨.character d.parity (d.exponent + c), rfl, ?_, rfl⟩
    exact (Complex.add_re d.exponent c).trans (by rw [hx.1, zero_add])
  | induced d =>
    change d.exponent.re = 0 ∧ 0 < d.weight at hx
    have hpos : (0 : ℝ) ≤ d.weight := by exact_mod_cast hx.2.le
    refine ⟨.discrete d.weight.natAbs (d.exponent + c), ?_, ?_, ?_⟩
    · simp [RealComplexTwist.realBlockComplexTwist, realBlockMoeglinData,
        characterOfParams_exponent, characterOfParams_weight, ne_of_gt hx.2]
    · simp only [datumExponent, Complex.add_re, hx.1, zero_add]
    · simp [datumDiscreteParameter, realDiscreteParameter, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hpos]

/-- Ordered induction of real discrete series is irreducible when each real
exponent difference in absolute value is less than one plus the absolute
difference of the two discrete-series parameters. -/
def RealDiscreteWeightedStripIrreducibilityStatement : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (δ : Blocks ℝ B) (t : Fin B.length → ℝ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    ∀ (s : Fin B.length → ℂ), Antitone (fun i => (s i).re) →
      (∀ i j, |(s i - s j).re| < 1 + |t i - t j|) →
      IsIrreducibleGKModule (inducedRep δ s) (inducedLie δ s)

set_option maxHeartbeats 3200000 in
theorem realDiscreteWeightedStripIrreducibility : RealDiscreteWeightedStripIrreducibilityStatement := by
  intro N B δ t hδ s hs hstrip
  choose x hxpar hxdisc hxt using fun i => (hδ i).2
  have hrank (i : Fin B.length) : (x i).rank = B.size i := by
    rw [← RealCartanBlockLayout.realRank_singleton]
    exact (hxpar i).1
  have horder := isRealLanglandsOrdered_twistedList x s (fun i => (hxdisc i).1) hs
  have hunlinked : IsRealMoeglinUnlinked (realTwistedList x s) := by
    choose d hd using fun i => exists_twisted_datum_with_parameter (x i) (s i) (hxdisc i)
    have hdata : (fun i => realBlockMoeglinData
        (RealComplexTwist.realBlockComplexTwist (s i) (x i))) = fun i => [d i] :=
      funext fun i => (hd i).1
    have hlist : realMoeglinData (realTwistedList x s) = List.ofFn d := by
      rw [realMoeglinData, realTwistedList, List.ofFn_eq_map, List.flatMap_map, hdata, List.ofFn_eq_map]
      induction List.finRange B.length with
      | nil => rfl
      | cons i l ih => simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
    rw [IsRealMoeglinUnlinked, hlist, List.pairwise_ofFn]
    intro i j _
    apply not_linked_of_weighted_strip
    have ht (l : Fin B.length) : datumDiscreteParameter (d l) = t l := (hd l).2.2.trans (hxt l)
    simpa only [Complex.sub_re, (hd i).2.1, (hd j).2.1, ht] using hstrip i j
  have hirr := realStandardIrreducibleCriterion N (realTwistedList x s)
    (realRank_twistedList x s hrank) horder hunlinked
  obtain ⟨e, he⟩ := exists_realInducedEquiv δ s x (fun i => (hδ i).1) hxpar _ rfl
  obtain ⟨hK, hL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp
    (symm_mem_coefficientIntertwiners e he)
  let := hirr.1
  refine ⟨e.symm.toEquiv.nontrivial, fun W hWK hWL => ?_⟩
  have hstable := isGKSubmodule_map_of_intertwine hK hL ⟨hWK, hWL⟩
  rcases hirr.2 _ hstable.1 hstable.2 with hbot | htop
  · exact Or.inl (Submodule.map_injective_of_injective e.symm.injective
      (by simpa only [Submodule.map_bot] using hbot))
  · exact Or.inr (Submodule.map_injective_of_injective e.symm.injective
      (by simpa only [Submodule.map_top, LinearEquiv.range] using htop))

end Langlands.NormalizedIntertwining.Archimedean
