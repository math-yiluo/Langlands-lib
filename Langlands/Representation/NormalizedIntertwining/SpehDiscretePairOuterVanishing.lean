import Langlands.Representation.NormalizedIntertwining.DiscretePairPoleReductionProof
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageReduction
import Langlands.Representation.NormalizedIntertwining.OppositeCompositionVanishing
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairInputs

/-!
# The scaled outer swap at a Speh–discrete pole

The regular reverse swap annihilates the scaled outer value. The outer blocks
are square-integrable, and simplicity for this pair gives the regular scaled
presentation.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis QuotientImage

universe uF uV

set_option maxHeartbeats 6000000 in
/-- The simple-pole result for square-integrable pairs gives a regular scaled
outer value annihilated by the regular reverse value at a Speh–discrete pole. -/
def SpehDiscretePairOuterVanishingStatement : Prop :=
  DiscretePairSimplePoleStatement.{uF, uV} →
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks n n' hn hn')),
    IsUnitarySquareIntegrableBlocks.{uF, uV} F.canonicalTopologicalData π →
  ∀ (Δ Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF})
    (hΔ : Δ.degree = n) (hΔ' : Δ'.degree = n'),
    F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ π 0) →
    F.canonicalTopologicalData.IsSegmentHead Δ' (hΔ'.symm ▸ π 1) →
  ∀ (ρ : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (ρ' : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank)),
    (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ →
    (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ' →
    (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.obj.representation) →
    (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ'.obj.representation) →
  ∀ (k : ℕ) (s : Fin 2 → ℂ), IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' k s →
    0 < k → k ≤ min Δ.length Δ'.length →
    let t : Fin 2 → ℂ := ![s 0 - (k : ℂ) / 2, s 1]
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let B' := permutedShape (Shahidi.twoBlocks n n' hn hn') σ
    let π' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B' := permutedBlocks σ π
    let t' := permutedParameter (B := Shahidi.twoBlocks n n' hn hn') σ t
    let c (v : Fin 2 → ℂ) : ℂ := 1 - RankinSelberg.spectralPoint
      F.canonicalTopologicalData.residueCardinality ((v 0 - v 1) - (t 0 - t 1))
    ∃ P Q : RationalFamily π π' id (permutedParameter (B := Shahidi.twoBlocks n n' hn hn') σ),
      IsNormalizedPresentation F ψ ν σ π P ∧ Q.IsRegularAt t ∧
      (∀ v : Fin 2 → ℂ, P.denAt v • Q.num v = (Q.denAt v * c v) • P.num v) ∧
      ∃ (R : RationalFamily π' (permutedBlocks (B := B') Fin.revPerm π') id
          (permutedParameter (B := B') Fin.revPerm)),
        IsNormalizedPresentation F ψ ν (B := B') Fin.revPerm π' R ∧ R.IsRegularAt t' ∧
        (R.value t').comp (Q.value t) = 0

private theorem outerPair_real_difference
    (l l' k : ℕ) (hll : k ≤ min l l') {d : ℝ}
    (hd : d = -(k : ℝ) - |((l : ℝ) - 1) / 2 - ((l' : ℝ) - 1) / 2|) :
    (∃ z : ℤ, d - (((l : ℝ) - 1) / 2 + ((l' : ℝ) - 1) / 2) = z) ∧
      -(1 + ((l : ℝ) - 1) / 2 + ((l' : ℝ) - 1) / 2) ≤ d := by
  have hkl : (k : ℝ) ≤ l := by exact_mod_cast (le_min_iff.mp hll).1
  have hkl' : (k : ℝ) ≤ l' := by exact_mod_cast (le_min_iff.mp hll).2
  rcases le_total l l' with h | h
  · have h' : (l : ℝ) ≤ l' := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith only [h'])] at hd
    refine ⟨⟨1 - (k : ℤ) - (l' : ℤ), ?_⟩, ?_⟩
    · push_cast
      linarith only [hd]
    · linarith only [hd, hkl]
  · have h' : (l' : ℝ) ≤ l := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith only [h'])] at hd
    refine ⟨⟨1 - (k : ℤ) - (l : ℤ), ?_⟩, ?_⟩
    · push_cast
      linarith only [hd]
    · linarith only [hd, hkl']

set_option maxHeartbeats 6000000 in
theorem spehDiscretePairOuterVanishing : SpehDiscretePairOuterVanishingStatement.{uF, uV} := by
  intro hsimple p _ F ψ ν n n' hn hn' π hπ Δ Δ' hΔ hΔ' hh hh' ρ ρ' hρ hρ' hρu hρ'u
    k s hs hk hll t σ B' π' t' c
  let T := F.canonicalTopologicalData
  let := T.topology
  let l : ℝ := ((Δ.length : ℝ) - 1) / 2
  let l' : ℝ := ((Δ'.length : ℝ) - 1) / 2
  have hl : (Δ.length : ℝ) = 2 * l + 1 := by dsimp [l]; ring
  have hl' : (Δ'.length : ℝ) = 2 * l' + 1 := by dsimp [l']; ring
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : (t 0 - t 1).re = -(k : ℝ) - |l - l'| := by
    change (s 0 - (k : ℂ) / 2 - s 1).re = _
    have he := hs.2
    change (s 0).re + (k : ℝ) / 2 + |l - l'| = (s 1).re at he
    norm_num [Complex.sub_re, Complex.div_re]
    linarith only [he]
  have him : (t 0 - t 1).im = (s 0 - s 1).im := by
    change (s 0 - (k : ℂ) / 2 - s 1).im = _
    norm_num [Complex.sub_im, Complex.div_im]
  have hneg : (t 0 - t 1).re < -|l - l'| := by linarith only [hd, hk']
  have hre : (t 0 - t 1).re < 0 := lt_of_lt_of_le hneg (neg_nonpos.mpr (abs_nonneg _))
  obtain ⟨hint, hmin⟩ := outerPair_real_difference Δ.length Δ'.length k hll hd
  have hsimp := hsimple p F ψ ν n n' hn hn' π
    (fun i => ⟨(hπ i).1, (hπ i).2.2⟩) Δ hΔ ρ hρ hρu hh Δ' hΔ' ρ' hρ' hρ'u hh' t
  have hconj := hs.1
  simp only [← him] at hconj
  have hp := And.intro hconj (And.intro hint (And.intro hmin hneg))
  obtain ⟨P, Q, hP, hQ, hrel⟩ := hsimp hp
  have hlink := (isLinked_complexTwistSegment_iff T Δ Δ' l l' hl hl' ρ hρ hρu ρ' hρ' hρ'u
    (t 0) (t 1) _ rfl hre).mpr hp
  let U : Set (Fin 2 → ℂ) := {v | (v 0 - v 1).re < -(1 + l + l')}
  have hU : IsOpen U := isOpen_lt
    (Complex.continuous_re.comp ((continuous_apply 0).sub (continuous_apply 1))) continuous_const
  have hne : U.Nonempty := by
    refine ⟨![((- (2 + l + l') : ℝ) : ℂ), 0], ?_⟩
    change (((- (2 + l + l') : ℝ) : ℂ) - 0).re < _
    rw [sub_zero, Complex.ofReal_re]
    linarith
  have hUirr (v : Fin 2 → ℂ) (hv : v ∈ U) :
      (induced T (Shahidi.twoBlocks n n' hn hn') π v).IsIrreducible := by
    have hl0 : 0 ≤ l := by
      have hm : (1 : ℝ) ≤ Δ.length := by exact_mod_cast Δ.length_pos
      linarith only [hl, hm]
    have hl0' : 0 ≤ l' := by
      have hm : (1 : ℝ) ≤ Δ'.length := by exact_mod_cast Δ'.length_pos
      linarith only [hl', hm]
    change (v 0 - v 1).re < -(1 + l + l') at hv
    have hv' : (v 0 - v 1).re < 0 := by linarith only [hv, hl0, hl0']
    have hnot : ¬ (complexTwistSegment T (v 0) Δ).IsLinked (complexTwistSegment T (v 1) Δ') := by
      intro hlink'
      have hp' := (isLinked_complexTwistSegment_iff T Δ Δ' l l' hl hl'
        ρ hρ hρu ρ' hρ' hρ'u (v 0) (v 1) _ rfl hv').mp hlink'
      exact (not_le_of_gt hv) hp'.2.2.1
    have hv₂ : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    exact (induced_isIrreducible_iff_not_isLinked_pair T (Nat.add_pos_left hn n') _ π
      (pairSegments T Δ Δ') (pairSegments_degree T hn hn' Δ hΔ Δ' hΔ')
      (pairSegments_isSegmentHead (hΔ := hΔ) (hΔ' := hΔ') hh hh') v
      hv₂).mpr hnot
  have ht' : StrictAnti fun i => (t' i).re := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    change (t 0).re < (t 1).re
    exact sub_neg.mp (by simpa only [Complex.sub_re] using hre)
  obtain ⟨⟨R, hR, hRreg⟩, hhead⟩ := strictLanglandsQuotientImage.{uF, uV} p F ψ ν (n + n')
    _ π' (fun i => hπ (σ⁻¹ i)) t' ht'
  have hns : ¬ Function.Surjective (R.value t') := by
    intro hsurj
    have hirr := (hhead (R.value t') ⟨R, hR, hRreg, rfl⟩).1
    have hI := isIrreducible_of_surjective_of_isIrreducible_range (R.value t') hsurj hirr
    exact (twoBlocks_doubleSwap_not_isIrreducible (π := π) (hΔ := hΔ) (hΔ' := hΔ')
      hh hh' t hlink) hI
  have hone : (Fin.revPerm : Equiv.Perm (Fin 2)) * Equiv.swap 0 1 = 1 := by decide
  have hzero := oppositeCompositionVanishing T (n + n') (Shahidi.twoBlocks n n' hn hn') π
    σ Fin.revPerm hone Q R U hU hne hUirr t hQ hRreg hns
  exact ⟨P, Q, hP, hQ, hrel, R, hR, hRreg, hzero⟩

end Langlands.NormalizedIntertwining
