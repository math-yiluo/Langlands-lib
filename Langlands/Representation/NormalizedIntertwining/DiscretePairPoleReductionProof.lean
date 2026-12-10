import Langlands.Representation.NormalizedIntertwining.AdjacentStripHolomorphy
import Langlands.Representation.NormalizedIntertwining.DiscretePairLinkage
import Langlands.Representation.NormalizedIntertwining.DiscretePairPoleReduction
import Langlands.Representation.NormalizedIntertwining.UnitaryIsomorphismReductionProof

/-! # Proof of the reduction of MW Lemma I.4 (i) to the simplicity of its poles -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory
open scoped _root_.Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

private theorem pairLPolynomial_ne_zero'
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n m : ℕ}
    {ρ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {ρ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    {L : ℂ[X]} (hL : IsBlockPairLPolynomial F ψ ν ρ ρ' L) : L ≠ 0 := by
  cases n <;> cases m
  · exact False.elim hL
  · exact False.elim hL
  · exact False.elim hL
  · exact RankinSelberg.IsLanglandsPairLPolynomial.ne_zero hL

set_option maxHeartbeats 1600000 in
/-- The argument of MW §I.4 for an adjacent exchange at a point with `Re(s_i - s_j) < 0`
(after MW §I.2, Lemma (ii)): if the induced representation `I(σπ, t')` at the point
`t' = σ(t)`, `t_i = s_i - s_j`, `t_k = 0` otherwise, is irreducible, then `N((i j), π, ·)` is
holomorphic at `s`. -/
theorem adjacentSwap_normalizedHolomorphic_of_isIrreducible
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π k).representation)
    {i j : Fin B.length} (hij : j.val = i.val + 1) (s : Fin B.length → ℂ)
    (hre : (s i - s j).re < 0)
    (hirrσ : letI := F.canonicalTopologicalData.topology
      (induced F.canonicalTopologicalData (permutedShape B (Equiv.swap i j))
        (permutedBlocks (Equiv.swap i j) π)
        (permutedParameter (Equiv.swap i j)
          (adjacentSlice i (adjacentDifference i j s)))).representation.IsIrreducible) :
    IsNormalizedHolomorphicAt F ψ ν (Equiv.swap i j) π s := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hBorel : BorelSpace F.Carrier := ⟨rfl⟩
  let σ := Equiv.swap i j
  have hne : i ≠ j := by
    intro h
    rw [h] at hij
    omega
  have hinversion : (i, j) ∈ permutationInversions B.length σ := by
    change (i, j) ∈ permutationInversions B.length (Equiv.swap i j)
    rw [permutationInversions_adjacentSwap hij.symm]
    exact Finset.mem_singleton_self _
  have htempπ (k : Fin B.length) :
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
        T.IsTempered (π k).representation :=
    ⟨(hπ k).1, (hπ k).2.1, Unramified.isTempered_of_isSquareIntegrable F T (hπ k).2.2⟩
  have hpos := hre
  have hirr (k : Fin B.length) :
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible :=
    ⟨(hπ k).1, (hπ k).2.1⟩
  have hunn := unnormalizedPresentationExistence_proof.{uF, uV}
  have hpair := inversionPairFactorsExistence.{uF, uV}
  obtain ⟨P₀, hP₀⟩ := hunn p F ψ ν N B π hirr σ
  obtain ⟨LP, eP, hLeP⟩ := hpair p F ψ ν N B π hirr σ
  obtain ⟨P, hP, hregP⟩ := exists_normalizedPresentation_adjacentSwap F ψ ν hij hLeP hP₀
  obtain ⟨L, e, U, hLe, hU, hcleared⟩ := hP
  have hL : L i j ≠ 0 := pairLPolynomial_ne_zero' ψ ν (hLe (i, j) hinversion).1
  let S := P.adjacentSliceRestriction hregP
  have hS : S.IsAdjacentSliceNormalization U L e := by
    intro z
    dsimp only
    rw [show S.denAt z = _ from P.adjacentSliceRestriction_denAt hregP z]
    exact hcleared (adjacentSlice i z)
  let z₀ : Unit → ℂ := adjacentDifference i j s
  have h₀ := U.exists_isRegularAt_adjacentSlice hij hU
  -- Every normalized slice presentation has vanishing numerator where its
  -- denominator vanishes at `z₀`.
  have hvan : ∀ P' : RationalFamily π (permutedBlocks σ π) (adjacentSlice i)
      (fun z => permutedParameter σ (adjacentSlice i z)),
      P'.IsAdjacentSliceNormalization U L e → P'.denAt z₀ = 0 → ∀ f, P'.num z₀ f = 0 := by
    intro P' hP' hz f
    let R' := P'.adjacentNormalizedSlicePullback U hBorel hij hU hL hP'
    have hR' : IsNormalizedPresentation F ψ ν σ π R' :=
      ⟨L, e, U, hLe, hU, P'.adjacentNormalizedSlicePullback_cleared U hBorel hij hU hL hP'⟩
    let t := adjacentSlice i z₀
    have hdiff : adjacentDifference i j t = z₀ := adjacentDifference_slice hne z₀
    have hR'den : R'.denAt t = 0 := by
      refine (RationalFamily.adjacentNormalizedSlicePullback_denAt P' U hBorel hij hU hL hP'
        t).trans ?_
      rw [hdiff]
      exact hz
    let Bσ := permutedShape B σ
    let πσ : Blocks.{uF, max uF uV} T Bσ := permutedBlocks σ π
    let t' : Fin Bσ.length → ℂ := permutedParameter σ t
    have htempσ (k : Fin Bσ.length) :
        Representation.IsIrreducible (πσ k).representation ∧ (πσ k).IsAdmissible ∧
          T.IsTempered (πσ k).representation :=
      htempπ (σ⁻¹ k)
    have hneg : 0 ≤ (t' i - t' j).re := by
      have hti : t' i = 0 := by
        change adjacentSlice i z₀ (σ⁻¹ i) = 0
        simp [adjacentSlice, σ, Equiv.swap_apply_left, hne.symm]
      have htj : t' j = z₀ () := by
        change adjacentSlice i z₀ (σ⁻¹ j) = z₀ ()
        simp [adjacentSlice, σ, Equiv.swap_apply_right]
      rw [hti, htj, zero_sub, Complex.neg_re, neg_nonneg]
      exact hpos.le
    let iσ : Fin Bσ.length := i
    let jσ : Fin Bσ.length := j
    have hijσ : jσ.val = iσ.val + 1 := hij
    obtain ⟨⟨Q', hQ', hQ'reg⟩, hQ'ne⟩ := htemp p F ψ ν N Bσ πσ htempσ σ t' fun ij hij' => by
      have hij'' : ij ∈ permutationInversions Bσ.length (Equiv.swap iσ jσ) := hij'
      rw [permutationInversions_adjacentSwap (i := iσ) (j := jσ) hijσ.symm] at hij''
      rw [Finset.mem_singleton.mp hij'']
      exact hneg
    obtain ⟨P₃, hP₃, hP₃reg⟩ := exists_identity_presentation (ψ := ψ) (ν := ν) hunn hirr
      (σ * σ) (Equiv.swap_mul_self i j)
    have hc := hcoc p F ψ ν N B π hirr σ σ R' Q' P₃ hR' hQ' hP₃ t
    rw [hR'den, zero_mul, zero_smul] at hc
    have hcf := congrArg (fun A => A f) hc
    simp only [Representation.IntertwiningMap.smul_apply] at hcf
    have h₁ : Q'.num t' (R'.num t f) = 0 := by
      have h₂ := (smul_eq_zero.mp hcf).resolve_left (hP₃reg t).1
      exact h₂
    have : (induced T Bσ πσ (id t')).representation.IsIrreducible := hirrσ
    have hvalue : Q'.value t' ≠ 0 := hQ'ne _ ⟨Q', hQ', hQ'reg, rfl⟩
    have hinj : Function.Injective (Q'.value t') :=
      (Representation.IsIrreducible.injective_or_eq_zero (Q'.value t')).resolve_right hvalue
    have hR'f : R'.num t f = 0 := by
      apply hinj
      rw [map_zero]
      change ((Q'.denAt t')⁻¹ • Q'.num t') (R'.num t f) = 0
      rw [Representation.IntertwiningMap.smul_apply, h₁, smul_zero]
    apply compactRestriction_injective (permutedParameter σ t)
    rw [P'.chart, map_zero]
    have hch := R'.chart t f
    rw [hR'f, map_zero] at hch
    have hnum : R'.chartNumerator (parameterPoint T t) =
        P'.chartNumerator (parameterPoint T (adjacentDifference i j t)) := by
      exact RationalFamily.adjacentSlicePullback_chartNumerator P' _ _ t
    rw [hnum, hdiff] at hch
    exact hch.symm
  obtain ⟨Q, hQ, hQreg⟩ :=
    RationalFamily.exists_regularAdjacentSlice_of_vanishing U hij h₀ z₀ hvan S hS
  refine ⟨Q.adjacentNormalizedSlicePullback U hBorel hij hU hL hQ,
    ⟨L, e, U, hLe, hU, Q.adjacentNormalizedSlicePullback_cleared U hBorel hij hU hL hQ⟩, ?_⟩
  change (Q.adjacentNormalizedSlicePullback U hBorel hij hU hL hQ).denAt s ≠ 0
  refine (RationalFamily.adjacentNormalizedSlicePullback_denAt Q U hBorel hij hU hL hQ s).trans_ne ?_
  exact hQreg

theorem fin_two_eq_or_eq {k l : Fin 2} (h : k ≠ l) (m : Fin 2) : m = k ∨ m = l := by
  revert k l m
  decide

section TwoBlocks

variable (T : F.TopologicalData)

/-- The segments `(Δ, Δ')` of the two blocks. -/
def pairSegments (Δ Δ' : T.Segment.{max uF uV, uF}) : Fin 2 → T.Segment.{max uF uV, uF} :=
  ![Δ, Δ']

theorem pairSegments_degree {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (Δ : T.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
    (Δ' : T.Segment.{max uF uV, uF}) (hΔ' : Δ'.degree = n') :
    ∀ k : Fin 2, (pairSegments T Δ Δ' k).degree = (Shahidi.twoBlocks n n' hn hn').size k := by
  intro k
  fin_cases k
  · exact hΔ
  · exact hΔ'

variable {T} {n n' : ℕ} {hn : 0 < n} {hn' : 0 < n'}
  {π : Blocks.{uF, max uF uV} T (Shahidi.twoBlocks n n' hn hn')}
  {Δ : T.Segment.{max uF uV, uF}} {hΔ : Δ.degree = n}
  {Δ' : T.Segment.{max uF uV, uF}} {hΔ' : Δ'.degree = n'}

theorem pairSegments_isSegmentHead (hh : T.IsSegmentHead Δ (hΔ.symm ▸ π 0))
    (hh' : T.IsSegmentHead Δ' (hΔ'.symm ▸ π 1)) :
    ∀ k : Fin 2, T.IsSegmentHead (pairSegments T Δ Δ' k)
      ((pairSegments_degree T hn hn' Δ hΔ Δ' hΔ' k).symm ▸ π k) := by
  intro k
  fin_cases k
  · exact hh
  · exact hh'

set_option maxHeartbeats 800000 in
/-- For two segment heads, `I(σπ, t')` with `t' = σ(s_0 - s_1, 0)` is irreducible when
`ν^(s_0 - s_1) Δ` and `Δ'` are not linked. -/
theorem twoBlocks_swapSlice_isIrreducible (hh : T.IsSegmentHead Δ (hΔ.symm ▸ π 0))
    (hh' : T.IsSegmentHead Δ' (hΔ'.symm ▸ π 1)) (s : Fin 2 → ℂ)
    (h : ¬ (complexTwistSegment T (s 0 - s 1) Δ).IsLinked (complexTwistSegment T 0 Δ')) :
    letI := T.topology
    (induced T (permutedShape (Shahidi.twoBlocks n n' hn hn') (Equiv.swap 0 1))
      (permutedBlocks (Equiv.swap 0 1) π)
      (permutedParameter (Equiv.swap 0 1)
        (adjacentSlice 0 (adjacentDifference 0 1 s)))).representation.IsIrreducible := by
  have hk : ∀ m : Fin 2, m = Equiv.swap (0 : Fin 2) 1 0 ∨ m = Equiv.swap (0 : Fin 2) 1 1 :=
    fin_two_eq_or_eq (by decide)
  rw [induced_isIrreducible_iff_not_isLinked_pair T (by omega)
    (permutedShape (Shahidi.twoBlocks n n' hn hn') (Equiv.swap 0 1))
    (permutedBlocks (Equiv.swap 0 1) π)
    (fun k => pairSegments T Δ Δ' ((Equiv.swap (0 : Fin 2) 1)⁻¹ k))
    (fun k => pairSegments_degree T hn hn' Δ hΔ Δ' hΔ' _)
    (fun k => pairSegments_isSegmentHead (hΔ := hΔ) (hΔ' := hΔ') hh hh' _) _ hk]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simpa only [permutedParameter, Equiv.Perm.inv_def, Equiv.symm_apply_apply, pairSegments,
    adjacentSlice, adjacentDifference, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, ↓reduceIte, h10, Fin.isValue] using h

set_option maxHeartbeats 800000 in
/-- For two segment heads with `ν^(s_0) Δ`, `ν^(s_1) Δ'` linked, the induced representation
`I(π, s)`, written as `I(w σπ, w σs)` for the transposition `σ` and the order reversal `w`
of the permuted blocks, is reducible. -/
theorem twoBlocks_doubleSwap_not_isIrreducible (hh : T.IsSegmentHead Δ (hΔ.symm ▸ π 0))
    (hh' : T.IsSegmentHead Δ' (hΔ'.symm ▸ π 1)) (s : Fin 2 → ℂ)
    (h : (complexTwistSegment T (s 0) Δ).IsLinked (complexTwistSegment T (s 1) Δ')) :
    letI := T.topology
    ¬ (induced T
      (permutedShape (permutedShape (Shahidi.twoBlocks n n' hn hn') (Equiv.swap 0 1))
        Fin.revPerm)
      (permutedBlocks Fin.revPerm (permutedBlocks (Equiv.swap 0 1) π))
      (permutedParameter Fin.revPerm
        (permutedParameter (Equiv.swap 0 1) s))).representation.IsIrreducible := by
  have hk : ∀ m : Fin 2, m = Fin.revPerm (Equiv.swap (0 : Fin 2) 1 0) ∨
      m = Fin.revPerm (Equiv.swap (0 : Fin 2) 1 1) :=
    fin_two_eq_or_eq (by decide)
  rw [induced_isIrreducible_iff_not_isLinked_pair T (by omega)
    (permutedShape (permutedShape (Shahidi.twoBlocks n n' hn hn') (Equiv.swap 0 1))
      Fin.revPerm)
    (permutedBlocks Fin.revPerm (permutedBlocks (Equiv.swap 0 1) π))
    (fun k => pairSegments T Δ Δ'
      ((Equiv.swap (0 : Fin 2) 1)⁻¹ ((Fin.revPerm : Equiv.Perm (Fin 2))⁻¹ k)))
    (fun k => pairSegments_degree T hn hn' Δ hΔ Δ' hΔ' _)
    (fun k => pairSegments_isSegmentHead (hΔ := hΔ) (hΔ' := hΔ') hh hh' _) _ hk]
  rw [not_not]
  convert h using 3 <;> rfl

end TwoBlocks

set_option maxHeartbeats 3200000 in
/-- MW §I.4, Lemma (i), p-adic case, from the normalized cocycle relation, tempered
holomorphy, the Langlands quotient image and the simplicity of the poles. -/
theorem discretePairPoleReduction : DiscretePairPoleReductionStatement.{uF, uV} := by
  intro hcoc htemp hlq hsimple p _ F ψ ν n n' hn hn' π hπ Δ hΔ ρ hρ hρu hh Δ' hΔ' ρ' hρ' hρ'u
    hh' s
  have hsimp := hsimple p F ψ ν n n' hn hn' π hπ Δ hΔ ρ hρ hρu hh Δ' hΔ' ρ' hρ' hρ'u hh' s
  intro σ s₀ t t' P
  let T := F.canonicalTopologicalData
  let := T.topology
  have hadm (k : Fin 2) : (π k).IsAdmissible :=
    Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible F T _ (π k).isSmooth
      (hπ k).1
  have ht : (Δ.length : ℝ) = 2 * t + 1 := by
    simp only [t]
    ring
  have ht' : (Δ'.length : ℝ) = 2 * t' + 1 := by
    simp only [t']
    ring
  have hlink : ∀ a b : ℂ, a - b = s₀ → s₀.re < 0 →
      ((complexTwistSegment T a Δ).IsLinked (complexTwistSegment T b Δ') ↔ P) :=
    fun a b hab hx =>
      isLinked_complexTwistSegment_iff T Δ Δ' t t' ht ht' ρ hρ hρu ρ' hρ' hρ'u a b s₀ hab hx
  by_cases hP : P
  · refine ⟨fun h => absurd hP h, fun _ => ⟨?_, hsimp hP⟩⟩
    rintro ⟨R, hR, hRreg⟩
    have hre : s₀.re < 0 := lt_of_lt_of_le hP.2.2.2 (neg_nonpos.mpr (abs_nonneg _))
    have hl := (hlink (s 0) (s 1) rfl hre).mpr hP
    let Bσ := permutedShape (Shahidi.twoBlocks n n' hn hn') σ
    let πσ : Blocks.{uF, max uF uV} T Bσ := permutedBlocks σ π
    let sσ : Fin Bσ.length → ℂ := permutedParameter σ s
    have hπσ (k : Fin Bσ.length) :
        Representation.IsIrreducible (πσ k).representation ∧ (πσ k).IsAdmissible ∧
          IsUnitarizable (πσ k).representation ∧ T.IsSquareIntegrable (πσ k).representation :=
      ⟨(hπ (σ⁻¹ k)).1, hadm (σ⁻¹ k), (hπ (σ⁻¹ k)).2.1, (hπ (σ⁻¹ k)).2.2⟩
    have hanti : Antitone (fun k : Fin Bσ.length => (sσ k).re) := by
      have hs01 : (s 0).re ≤ (s 1).re := by
        have := hre
        simp only [s₀, Complex.sub_re] at this
        linarith
      intro a b hab
      have h2 : ∀ m : Fin 2, m = 0 ∨ m = 1 := by decide
      rcases h2 a with ha | ha <;> rcases h2 b with hb | hb <;> subst ha hb
      · exact le_rfl
      · exact hs01
      · exact absurd hab (show ¬ ((1 : Fin 2) ≤ 0) by decide)
      · exact le_rfl
    obtain ⟨⟨Q, hQ, hQreg⟩, himg⟩ := hlq p F ψ ν (n + n') Bσ πσ hπσ sσ hanti
    have hone : (Fin.revPerm : Equiv.Perm (Fin 2)) * Equiv.swap 0 1 = 1 := by decide
    have hbij := bijective_comp_of_product_eq_one hcoc
      unnormalizedPresentationExistence_proof.{uF, uV}
      (fun k => ⟨(hπ k).1, hadm k⟩) (σ := σ) (σ' := Fin.revPerm) hone hR hQ hRreg hQreg
    have hsurj : Function.Surjective (Q.value sσ) := fun y => by
      obtain ⟨x, hx⟩ := hbij.2 y
      exact ⟨_, hx⟩
    have hhead := himg (Q.value sσ) ⟨Q, hQ, hQreg, rfl⟩
    have hirr := isIrreducible_of_surjective_of_isIrreducible_range _ hsurj hhead.1
    exact twoBlocks_doubleSwap_not_isIrreducible (hΔ := hΔ) (hΔ' := hΔ') hh hh' s hl hirr
  · refine ⟨fun _ => ?_, fun h => absurd h hP⟩
    by_cases hre : 0 ≤ s₀.re
    · have htempπ (k : Fin 2) :
          Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
            T.IsTempered (π k).representation :=
        ⟨(hπ k).1, hadm k, Unramified.isTempered_of_isSquareIntegrable F T (hπ k).2.2⟩
      refine (htemp p F ψ ν (n + n') _ π htempπ σ s fun ij hij' => ?_).1
      change ij ∈ permutationInversions 2 (Equiv.swap 0 1) at hij'
      rw [permutationInversions_adjacentSwap (i := 0) (j := 1) rfl, Finset.mem_singleton] at hij'
      subst hij'
      exact hre
    have hre := not_le.mp hre
    exact adjacentSwap_normalizedHolomorphic_of_isIrreducible hcoc htemp ψ ν π
      (fun k => ⟨(hπ k).1, hadm k, (hπ k).2.2⟩) (i := 0) (j := 1) rfl s hre
      (twoBlocks_swapSlice_isIrreducible (hΔ := hΔ) (hΔ' := hΔ') hh hh' s
        (fun hl => hP ((hlink s₀ 0 (sub_zero s₀) hre).mp hl)))

end Langlands.NormalizedIntertwining
