import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteOppositeRegularity
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteSeriesStripIrreducibilityProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteNonvanishing
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphyAssembly
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInversionHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentImageReductionProof

/-! # The real discrete-series inversion half-plane -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
  BlockShape AdjacentIntegral LeviTensor
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

open private standard_parameter from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardAdjacentHolomorphy

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "PS" => realParameterSystem

variable {n : ℕ} {B : BlockShape n} {π : Blocks ℝ B} {i j : Fin B.length}

set_option maxHeartbeats 1500000 in
private theorem pair_adjacent_inversionHolomorphy (a : ℝˣ) (hB : B.length = 2)
    (hπ : ∀ l, (π l).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock PS (π l) x)
    (hij : i.val + 1 = j.val) (s : Fin B.length → ℂ) (hs : -1 < (s i - s j).re) :
    IsNormalizedHolomorphicAt PS a (Equiv.swap i j) π s := by
  by_cases h : 0 ≤ (s i - s j).re
  · exact realDiscreteAdjacentHolomorphy_of_unnormalized realUnnormalizedPresentationExistence
      a n B π hπ i j hij s h
  let σ := Equiv.swap i j
  let C := permutedShape B σ
  let i' : Fin C.length := i
  let j' : Fin C.length := j
  let τ := Equiv.swap i' j'
  let δ := permutedBlocks σ π
  let t := permutedParameter σ s
  have hC : C.length = 2 := hB
  have hδ (l : Fin C.length) := hπ (σ⁻¹ l)
  have hgap : (t i' - t j').re = -(s i - s j).re := by
    change (s (σ⁻¹ i) - s (σ⁻¹ j)).re = _
    rw [show σ⁻¹ = Equiv.swap i j from swap_inv_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
      ← neg_sub, Complex.neg_re]
  have hlo : 0 < (t i' - t j').re := by rw [hgap]; exact neg_pos.mpr (lt_of_not_ge h)
  have hhi : (t i' - t j').re < 1 := by rw [hgap]; linarith
  have hi : i'.val = 0 := by
    have := j.isLt
    change i.val = 0
    omega
  have hj : j'.val = 1 := by
    change j.val = 1
    change i.val = 0 at hi
    omega
  have hcases (l : Fin C.length) : l = i' ∨ l = j' := by
    have hl := l.isLt
    rcases (show l.val = 0 ∨ l.val = 1 by omega) with hzero | hone
    · exact Or.inl (Fin.ext (hzero.trans hi.symm))
    · exact Or.inr (Fin.ext (hone.trans hj.symm))
  have hord : Antitone (fun l => (t l).re) := by
    intro l k hlk
    rcases hcases l with hl | hl <;> rcases hcases k with hk | hk <;> rw [hl, hk] at hlk ⊢
    · exact le_of_lt (by simpa only [Complex.sub_re, sub_pos] using hlo)
    · have hval : j'.val ≤ i'.val := hlk
      omega
  have hstrip (l k : Fin C.length) : |(t l - t k).re| < 1 := by
    simp only [Complex.sub_re] at hlo hhi
    rcases hcases l with hl | hl <;> rcases hcases k with hk | hk <;>
      rw [hl, hk, Complex.sub_re, abs_lt] <;> exact ⟨by linarith, by linarith⟩
  obtain ⟨Q, hQ, hQs⟩ := realDiscreteAdjacentHolomorphy_of_unnormalized
    realUnnormalizedPresentationExistence a n C δ hδ i' j' hij t (le_of_lt hlo)
  have hnon := realDiscreteStrictNonvanishing a n C δ hδ τ t
    (fun p hp => by
      obtain rfl := mem_swap_inversions (B := C) hij.symm hp
      exact hlo) (Q.value t) ⟨Q, hQ, hQs, rfl⟩
  have hInj := injective_of_isIrreducibleGKModule (Q.value t).2
    (realDiscreteSeriesStripIrreducibility n C δ hδ t hord hstrip)
    (fun he => hnon (Subtype.ext he))
  exact realDiscreteAdjacentHolomorphicAt_of_opposite_injective hij hπ hQ hQs hInj

private theorem standard_data (x : Fin B.length → RealBlock)
    (hr : ∀ l, (x l).rank = B.size l) (hd : ∀ l, IsRealUnitaryDiscreteBlock (x l)) :
    ∀ l, ((realStandardSingletonBlocks B x) l).IsIrreducibleAdmissible ∧
      IsRealLanglandsParameter ((realStandardSingletonBlocks B x) l) [x l] ∧
      ∃ v, IsDiscreteSeriesBlock PS ((realStandardSingletonBlocks B x) l) v := by
  intro l
  have hparam : IsRealLanglandsParameter ((realStandardSingletonBlocks B x) l) [x l] := by
    change IsRealLanglandsParameter (realStandardBlock (B.size l) [x l]) [x l]
    rw [← hr l]
    exact standard_parameter (x l) (hd l)
  have hadm : ((realStandardSingletonBlocks B x) l).IsIrreducibleAdmissible := by
    change (realStandardBlock (B.size l) [x l]).IsIrreducibleAdmissible
    rw [← hr l]
    exact isIrreducibleAdmissible_realStandardBlock_singleton (x l)
  exact ⟨hadm, hparam, realDiscreteParameter (x l), x l, hparam, hd l, rfl⟩

/-- The real adjacent normalized swaps are regular when the exchanged real
parameter difference is greater than \(-1\). -/
def RealDiscreteAdjacentInversionHolomorphyStatement : Prop :=
  DiscreteSeriesAdjacentInversionHolomorphyFor ℝ PS {r | -1 < r}

set_option maxHeartbeats 1500000 in
theorem realDiscreteAdjacentInversionHolomorphy : RealDiscreteAdjacentInversionHolomorphyStatement := by
  intro a n B π hπ i j hij s hs
  choose v x hx hd _ using fun l => (hπ l).2
  have hr (l : Fin B.length) : (x l).rank = B.size l := by
    rw [← RealCartanBlockLayout.realRank_singleton]
    exact (hx l).1
  let δ := realStandardSingletonBlocks B x
  have hδ := standard_data x hr hd
  let C := pairShape B (i := i) (j := j)
  let y := pairEntries i j x
  have hdy (l : Fin 2) : IsRealUnitaryDiscreteBlock (y l) := by
    fin_cases l
    · exact hd i
    · exact hd j
  have hδ₂ := standard_data (B := C) y (pairRanks x hr) hdy
  have hpair := pair_adjacent_inversionHolomorphy (B := C) (i := 0) (j := 1) a rfl
    (fun l => ⟨(hδ₂ l).1, (hδ₂ l).2.2⟩) (by change (0 : ℕ) + 1 = 1; rfl)
    (pairEntries i j s) (show -1 < (s i - s j).re from hs)
  have hδhol := normalizedHolomorphicAt_of_pair hij realUnnormalizedPresentationExistence a x hr
    (fun l => (hδ l).1) (fun l => (hδ l).2.1) s hpair
  choose E hE using fun l => exists_blockEquiv (π l) (x l) (hπ l).1 (hx l)
  exact realNormalizedHolomorphyTransfer realUnnormalizedPresentationExistence a n B δ π
    (fun l => (hδ l).1) (fun l => (hπ l).1) E
    (fun l k v => (hE l).map_realStandardRep k v)
    (fun l X v => (hE l).map_realStandardLie (1 ⊗ₜ X) v)
    (Equiv.swap i j) s hδhol

/-- The real discrete-series normalized intertwiners are regular when every
inverted real parameter difference is greater than \(-1\). -/
def RealDiscreteInversionHolomorphyStatement : Prop :=
  DiscreteSeriesInversionHolomorphyFor ℝ PS {r | -1 < r}

theorem realDiscreteInversionHolomorphy : RealDiscreteInversionHolomorphyStatement :=
  discreteSeriesInversionHalfPlane.2 realDiscreteAdjacentInversionHolomorphy

end Langlands.NormalizedIntertwining.Archimedean
