import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscretePairHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteInversionHolomorphy

/-! # Real discrete-series inversion holomorphy with a lattice condition -/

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

/-- The half-plane and off-lattice conditions for one real discrete-series
inversion of exponent difference `d` and discrete parameters `t` and `u`. -/
abbrev RealDiscreteSwapRegularDifference (t u d : ℝ) : Prop :=
  -1 < d ∨ ∀ z : ℤ, d - (t + u) ≠ z

set_option maxHeartbeats 2400000 in
private theorem realDiscreteAdjacentHolomorphic_offLattice (a : ℝˣ) {N : ℕ} (B : BlockShape N)
    (π : Blocks ℝ B) (t : Fin B.length → ℝ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (π i) (t i))
    (i j : Fin B.length) (hij : i.val + 1 = j.val) (s : Fin B.length → ℂ)
    (hs : ∀ z : ℤ, (s i - s j).re - (t i + t j) ≠ z) :
    IsNormalizedHolomorphicAt realParameterSystem a (Equiv.swap i j) π s := by
  choose x hx hd ht using fun l => (hπ l).2
  have hr (l : Fin B.length) : (x l).rank = B.size l := by
    rw [← RealCartanBlockLayout.realRank_singleton]
    exact (hx l).1
  let δ := realStandardSingletonBlocks B x
  have hδ := standard_data x hr hd
  let C := pairShape B (i := i) (j := j)
  let y := pairEntries i j x
  let u := pairEntries i j t
  have hdy (l : Fin 2) : IsRealUnitaryDiscreteBlock (y l) := by
    fin_cases l
    · exact hd i
    · exact hd j
  have hty (l : Fin 2) : realDiscreteParameter (y l) = u l := by
    fin_cases l
    · exact ht i
    · exact ht j
  have hδ₂ := standard_data (B := C) y (pairRanks x hr) hdy
  have hpair := discretePairHolomorphy.1 a _ C rfl (realStandardSingletonBlocks C y) u
    (fun l => ⟨(hδ₂ l).1, y l, (hδ₂ l).2.1, hdy l, hty l⟩)
    (Equiv.swap (0 : Fin 2) 1) (pairEntries i j s) (by
      intro p q hp
      fin_cases p <;> fin_cases q
      · exact (lt_irrefl _ hp).elim
      · exact hs
      · change (1 : ℕ) < 0 at hp
        omega
      · exact (lt_irrefl _ hp).elim)
  have hδhol := normalizedHolomorphicAt_of_pair hij realUnnormalizedPresentationExistence a x hr
    (fun l => (hδ l).1) (fun l => (hδ l).2.1) s hpair
  choose E hE using fun l => exists_blockEquiv (π l) (x l) (hπ l).1 (hx l)
  exact realNormalizedHolomorphyTransfer realUnnormalizedPresentationExistence a N B δ π
    (fun l => (hδ l).1) (fun l => (hπ l).1) E
    (fun l k v => (hE l).map_realStandardRep k v)
    (fun l X v => (hE l).map_realStandardLie (1 ⊗ₜ X) v)
    (Equiv.swap i j) s hδhol

/-- Each inverted pair may satisfy either the real discrete-series
half-plane bound or the off-lattice condition of Mœglin–Waldspurger I.4 (ii). -/
def RealDiscreteOffLatticeInversionStatement : Prop :=
  ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N) (π : Blocks ℝ B) (t : Fin B.length → ℝ),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (π i) (t i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ,
        RealDiscreteSwapRegularDifference (t ij.1) (t ij.2) (s ij.1 - s ij.2).re) →
        IsNormalizedHolomorphicAt realParameterSystem a σ π s

set_option maxHeartbeats 3000000 in
theorem realDiscreteOffLatticeInversion : RealDiscreteOffLatticeInversionStatement := by
  intro a N B π t hπ σ s hs
  generalize hk : permutationInversionCount B.length σ = k
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    have hδ (i : Fin B.length) : (π i).IsIrreducibleAdmissible ∧
        ∃ v : ℝ, IsDiscreteSeriesBlock realParameterSystem (π i) v :=
      ⟨(hπ i).1, t i, (hπ i).2⟩
    have ht (i : Fin B.length) : IsTemperedBlock realParameterSystem (π i) := by
      obtain ⟨p, hp, hpDisc, _⟩ := (hπ i).2
      refine ⟨[p], hp, fun q hq => ?_⟩
      obtain rfl := List.mem_singleton.mp hq
      exact hpDisc.1
    obtain ⟨ds, hds, hz⟩ := exists_temperedBlockParameters realParameterSystem ht
    by_cases hσ : σ = 1
    · subst σ
      exact normalizedHolomorphicAt_one realParameterSystem a π s hds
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
    have hfirst : IsNormalizedHolomorphicAt realParameterSystem a v π s := by
      rcases hs _ hpair with hs | hs
      · exact realDiscreteAdjacentInversionHolomorphy a N B π hδ i j hij.symm s hs
      · exact realDiscreteAdjacentHolomorphic_offLattice a B π t hπ i j hij.symm s hs
    have hdesc : permutationInversionCount B.length u < k := by omega
    have hs' (ij) (hij : ij ∈ permutationInversions B.length u) :
        RealDiscreteSwapRegularDifference (t (v⁻¹ ij.1)) (t (v⁻¹ ij.2))
          (permutedParameter v s ij.1 - permutedParameter v s ij.2).re := by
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
