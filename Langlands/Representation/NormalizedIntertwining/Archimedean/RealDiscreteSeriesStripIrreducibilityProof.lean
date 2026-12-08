import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteSeriesStripIrreducibility
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealStandard
import Langlands.Representation.Archimedean.RealStandardIrreducibleCriterionProof

/-!
# Irreducibility of ordered real discrete series induction in the open unit strip

The real exponent bound excludes the links in Speh's irreducibility criterion.
The twisted real standard module is then irreducible, and the block induction
inherits irreducibility through the equivariant linear equivalence.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open LeviTensor

attribute [local instance 100] LieRing.ofAssociativeRing

private def datumExponent : MoeglinDatum → ℂ
  | .character _ z => z
  | .discrete _ z => z

private theorem not_linked_of_abs_re_sub_lt_one {a b : MoeglinDatum}
    (h : |(datumExponent a - datumExponent b).re| < 1) : ¬ a.IsLinked b := by
  have noPositiveShift {z w : ℂ} {p k : ℕ} (hk : 0 < k)
      (hdiff : |(z - w).re| < 1) :
      z - w ≠ (p : ℂ) / 2 + k := by
    intro he
    have hre := congrArg Complex.re he
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re] at hre
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith [(abs_lt.mp hdiff).2]
  have noShiftEitherWay {z w : ℂ} {p k : ℕ} (hk : 0 < k)
      (hdiff : |(z - w).re| < 1) :
      ¬ (z - w = (p : ℂ) / 2 + k ∨ w - z = (p : ℂ) / 2 + k) := by
    have hreverse : |(w - z).re| < 1 := by
      simpa only [Complex.sub_re, abs_sub_comm w.re z.re] using hdiff
    intro he
    exact he.elim (noPositiveShift hk hdiff) (noPositiveShift hk hreverse)
  intro hlink
  cases a <;> cases b
  · obtain ⟨k, hk, he, _⟩ := hlink
    have hre := congrArg Complex.re he
    simp only [Complex.intCast_re] at hre
    simp only [datumExponent, hre, abs_lt] at h
    have hlow : (-1 : ℤ) < k := by exact_mod_cast h.1
    have hhigh : k < (1 : ℤ) := by exact_mod_cast h.2
    omega
  · obtain ⟨k, hk, he⟩ := hlink
    exact noShiftEitherWay hk h he.symm
  · obtain ⟨k, hk, he⟩ := hlink
    exact noShiftEitherWay hk h he
  · obtain ⟨k, hk, he⟩ := hlink
    exact noShiftEitherWay hk h he

private theorem exists_twisted_datum (x : RealBlock) (c : ℂ)
    (hx : IsRealUnitaryDiscreteBlock x) :
    ∃ d : MoeglinDatum,
      realBlockMoeglinData (RealComplexTwist.realBlockComplexTwist c x) = [d] ∧
        (datumExponent d).re = c.re := by
  cases x with
  | character d =>
    refine ⟨.character d.parity (d.exponent + c), rfl, ?_⟩
    change d.exponent.re = 0 ∧ True at hx
    simp only [datumExponent, Complex.add_re, hx.1, zero_add]
  | induced d =>
    change d.exponent.re = 0 ∧ 0 < d.weight at hx
    refine ⟨.discrete d.weight.natAbs (d.exponent + c), ?_, ?_⟩
    · simp [RealComplexTwist.realBlockComplexTwist, realBlockMoeglinData,
        characterOfParams_exponent, characterOfParams_weight, ne_of_gt hx.2]
    · simp only [datumExponent, Complex.add_re, hx.1, zero_add]

/-- Ordered induction in the real open unit strip is irreducible. -/
theorem realDiscreteSeriesStripIrreducibility :
    RealDiscreteSeriesStripIrreducibilityStatement := by
  intro N B δ hδ s hs hstrip
  have hparams : ∀ i, ∃ x : RealBlock,
      IsRealLanglandsParameter (δ i) [x] ∧ IsRealUnitaryDiscreteBlock x := by
    intro i
    obtain ⟨_, x, hpar, hdisc, _⟩ := (hδ i).2
    exact ⟨x, hpar, hdisc⟩
  choose x hxpar hxdisc using hparams
  have hrank : ∀ i, (x i).rank = B.size i := fun i => by
    rw [← RealCartanBlockLayout.realRank_singleton]
    exact (hxpar i).1
  have horder := isRealLanglandsOrdered_twistedList x s (fun i => (hxdisc i).1) hs
  have hunlinked : IsRealMoeglinUnlinked (realTwistedList x s) := by
    choose d hd using fun i => exists_twisted_datum (x i) (s i) (hxdisc i)
    have hdata : (fun i => realBlockMoeglinData
        (RealComplexTwist.realBlockComplexTwist (s i) (x i))) = fun i => [d i] :=
      funext fun i => (hd i).1
    have hlist : realMoeglinData (realTwistedList x s) = List.ofFn d := by
      rw [realMoeglinData, realTwistedList, List.ofFn_eq_map, List.flatMap_map, hdata]
      rw [List.ofFn_eq_map]
      induction List.finRange B.length with
      | nil => rfl
      | cons i l ih =>
        simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
    rw [IsRealMoeglinUnlinked, hlist, List.pairwise_ofFn]
    intro i j _
    apply not_linked_of_abs_re_sub_lt_one
    simpa only [Complex.sub_re, (hd i).2, (hd j).2] using hstrip i j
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
