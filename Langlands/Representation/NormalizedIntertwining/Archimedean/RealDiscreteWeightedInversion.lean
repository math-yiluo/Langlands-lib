import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteWeightedStrip
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteOffLatticeInversion

/-! # Real discrete-series inversion holomorphy with the weighted strip -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
  BlockShape AdjacentIntegral LeviTensor
open scoped TensorProduct
open private standard_data from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteInversionHolomorphy
open private discreteSeries_normalizedHolomorphicAt_mul from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInversionHolomorphy

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "PS" => realParameterSystem

set_option maxHeartbeats 3200000 in
private theorem pair_weightedAdjacent (a : ℝˣ) {N : ℕ} (B : BlockShape N) (hB : B.length = 2)
    (π : Blocks ℝ B) (t : Fin B.length → ℝ)
    (hπ : ∀ l, (π l).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock PS (π l) (t l))
    (i j : Fin B.length) (hij : i.val + 1 = j.val) (s : Fin B.length → ℂ)
    (hs : -(1 + |t i - t j|) < (s i - s j).re) :
    IsNormalizedHolomorphicAt PS a (Equiv.swap i j) π s := by
  have hπ' (l : Fin B.length) : (π l).IsIrreducibleAdmissible ∧ ∃ x, IsDiscreteSeriesBlock PS (π l) x :=
    ⟨(hπ l).1, t l, (hπ l).2⟩
  by_cases h : 0 ≤ (s i - s j).re
  · exact realDiscreteAdjacentHolomorphy_of_unnormalized realUnnormalizedPresentationExistence
      a N B π hπ' i j hij s h
  let σ := Equiv.swap i j
  let C := permutedShape B σ
  let i' : Fin C.length := i
  let j' : Fin C.length := j
  let δ := permutedBlocks σ π
  let z := permutedParameter σ s
  let v (l : Fin C.length) := t (σ⁻¹ l)
  have hδ (l : Fin C.length) := hπ (σ⁻¹ l)
  have hδ' (l : Fin C.length) := hπ' (σ⁻¹ l)
  have hgap : (z i' - z j').re = -(s i - s j).re := by
    change (s (σ⁻¹ i) - s (σ⁻¹ j)).re = _
    rw [show σ⁻¹ = Equiv.swap i j from swap_inv_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
      ← neg_sub, Complex.neg_re]
  have hv : |v i' - v j'| = |t i - t j| := by
    change |t (σ⁻¹ i) - t (σ⁻¹ j)| = _
    rw [show σ⁻¹ = Equiv.swap i j from swap_inv_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, abs_sub_comm]
  have hlo : 0 < (z i' - z j').re := by rw [hgap]; exact neg_pos.mpr (lt_of_not_ge h)
  have hhi : (z i' - z j').re < 1 + |v i' - v j'| := by rw [hgap, hv]; linarith
  have hcases (l : Fin C.length) : l = i' ∨ l = j' := by
    have hC : C.length = 2 := hB
    have hi : i'.val = 0 := by
      have := j.isLt
      change i.val = 0
      omega
    have hj : j'.val = 1 := by
      change j.val = 1
      change i.val = 0 at hi
      omega
    rcases (show l.val = 0 ∨ l.val = 1 by have := l.isLt; omega) with hz | ho
    · exact Or.inl (Fin.ext (hz.trans hi.symm))
    · exact Or.inr (Fin.ext (ho.trans hj.symm))
  have hord : Antitone (fun l => (z l).re) := by
    intro l k hlk
    rcases hcases l with hl | hl <;> rcases hcases k with hk | hk <;> rw [hl, hk] at hlk ⊢
    · exact le_of_lt (by simpa only [Complex.sub_re, sub_pos] using hlo)
    · have hval : j'.val ≤ i'.val := hlk
      omega
  have hForward : |(z i' - z j').re| < 1 + |v i' - v j'| :=
    (abs_of_pos hlo).trans_lt hhi
  have hstrip (l k : Fin C.length) : |(z l - z k).re| < 1 + |v l - v k| := by
    rcases hcases l with hl | hl <;> rcases hcases k with hk | hk <;> rw [hl, hk]
    · simp
    · exact hForward
    · simpa only [Complex.sub_re, abs_sub_comm (z j').re (z i').re, abs_sub_comm (v j') (v i')] using hForward
    · simp
  obtain ⟨Q, hQ, hQs⟩ := realDiscreteAdjacentHolomorphy_of_unnormalized
    realUnnormalizedPresentationExistence a N C δ hδ' i' j' hij z hlo.le
  have hnon := realDiscreteStrictNonvanishing a N C δ hδ' (Equiv.swap i' j') z
    (fun p hp => by
      obtain rfl := mem_swap_inversions (B := C) hij.symm hp
      exact hlo) (Q.value z) ⟨Q, hQ, hQs, rfl⟩
  have hInj := injective_of_isIrreducibleGKModule (Q.value z).2
    (realDiscreteWeightedStripIrreducibility N C δ v hδ z hord hstrip)
    (fun he => hnon (Subtype.ext he))
  exact realDiscreteAdjacentHolomorphicAt_of_opposite_injective hij hπ' hQ hQs hInj

set_option maxHeartbeats 3200000 in
private theorem realWeightedAdjacent (a : ℝˣ) {N : ℕ} (B : BlockShape N) (π : Blocks ℝ B)
    (t : Fin B.length → ℝ)
    (hπ : ∀ l, (π l).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock PS (π l) (t l))
    (i j : Fin B.length) (hij : i.val + 1 = j.val) (s : Fin B.length → ℂ)
    (hs : -(1 + |t i - t j|) < (s i - s j).re) :
    IsNormalizedHolomorphicAt PS a (Equiv.swap i j) π s := by
  choose x hx hd ht using fun l => (hπ l).2
  have hr (l : Fin B.length) : (x l).rank = B.size l := by
    rw [← RealCartanBlockLayout.realRank_singleton]
    exact (hx l).1
  let δ := realStandardSingletonBlocks B x
  have hδ := standard_data x hr hd
  let C := pairShape B (i := i) (j := j)
  let y := pairEntries i j x
  let v := pairEntries i j t
  have hdy (l : Fin 2) : IsRealUnitaryDiscreteBlock (y l) := by
    fin_cases l
    · exact hd i
    · exact hd j
  have hty (l : Fin 2) : realDiscreteParameter (y l) = v l := by
    fin_cases l
    · exact ht i
    · exact ht j
  have hδ₂ := standard_data (B := C) y (pairRanks x hr) hdy
  have hpair := pair_weightedAdjacent a C rfl (realStandardSingletonBlocks C y) v
    (fun l => ⟨(hδ₂ l).1, y l, (hδ₂ l).2.1, hdy l, hty l⟩)
    (0 : Fin 2) (1 : Fin 2) rfl (pairEntries i j s) hs
  have hδhol := normalizedHolomorphicAt_of_pair hij realUnnormalizedPresentationExistence a x hr
    (fun l => (hδ l).1) (fun l => (hδ l).2.1) s hpair
  choose E hE using fun l => exists_blockEquiv (π l) (x l) (hπ l).1 (hx l)
  exact realNormalizedHolomorphyTransfer realUnnormalizedPresentationExistence a N B δ π
    (fun l => (hδ l).1) (fun l => (hπ l).1) E
    (fun l k v' => (hE l).map_realStandardRep k v')
    (fun l X v' => (hE l).map_realStandardLie (1 ⊗ₜ X) v')
    (Equiv.swap i j) s hδhol

/-- Real discrete-series permutation intertwiners are regular when each
inverted real difference exceeds the negative of its weighted strip width. -/
def RealDiscreteWeightedInversionStatement : Prop :=
  ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N) (π : Blocks ℝ B) (t : Fin B.length → ℝ),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock PS (π i) (t i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, -(1 + |t ij.1 - t ij.2|) < (s ij.1 - s ij.2).re) →
        IsNormalizedHolomorphicAt PS a σ π s

set_option maxHeartbeats 3200000 in
theorem realDiscreteWeightedInversion : RealDiscreteWeightedInversionStatement := by
  intro a N B π t hπ σ s hs
  generalize hk : permutationInversionCount B.length σ = k
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    have hδ (i : Fin B.length) : (π i).IsIrreducibleAdmissible ∧ ∃ v, IsDiscreteSeriesBlock PS (π i) v :=
      ⟨(hπ i).1, t i, (hπ i).2⟩
    have ht (i : Fin B.length) : IsTemperedBlock PS (π i) := by
      obtain ⟨p, hp, hpDisc, _⟩ := (hπ i).2
      refine ⟨[p], hp, fun q hq => ?_⟩
      obtain rfl := List.mem_singleton.mp hq
      exact hpDisc.1
    obtain ⟨ds, hds, hz⟩ := exists_temperedBlockParameters PS ht
    by_cases hσ : σ = 1
    · subst σ
      exact normalizedHolomorphicAt_one PS a π s hds
    obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_adjacent_descent hσ
    let v := Equiv.swap i j
    let u := σ * v
    have huv : u * v = σ := by simp [u, v, mul_assoc]
    have hcount : permutationInversionCount B.length u + 1 = permutationInversionCount B.length σ :=
      permutationInversionCount_mul_simpleReflection hij.symm hd
    have hlen : permutationInversionCount B.length (u * v) =
        permutationInversionCount B.length u + permutationInversionCount B.length v := by
      rw [huv, show permutationInversionCount B.length v = 1 from
        permutationInversionCount_simpleReflection hij.symm, hcount]
    have hijlt : i < j := by omega
    have hpair : (i, j) ∈ permutationInversions B.length σ :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hijlt, hd⟩
    have hfirst := realWeightedAdjacent a B π t hπ i j hij.symm s (hs _ hpair)
    have hdesc : permutationInversionCount B.length u < k := by omega
    have hs' (ij) (hij : ij ∈ permutationInversions B.length u) :
        -(1 + |t (v⁻¹ ij.1) - t (v⁻¹ ij.2)|) < (permutedParameter v s ij.1 - permutedParameter v s ij.2).re := by
      refine hs (v.symm ij.1, v.symm ij.2) ?_
      rw [← huv, (permutationInversions_mul_of_length_additive u v hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ij, hij, rfl⟩)
    have hsecond := ih _ hdesc (B := permutedShape B v) (π := permutedBlocks v π)
      (t := fun l => t (v⁻¹ l)) (fun l => hπ (v⁻¹ l)) u (permutedParameter v s) hs' rfl
    exact huv ▸ discreteSeries_normalizedHolomorphicAt_mul inducedDeepConeIntegrability.1
      lengthAdditiveDiscreteSeriesCocycle.1 (realPairEpsilon_differentiable a)
      hδ hlen hds ((realNormalizingFactors_ne_zero_of_tempered (u * v) ds 0 hz).1 (by simp))
      hfirst hsecond

end Langlands.NormalizedIntertwining.Archimedean
