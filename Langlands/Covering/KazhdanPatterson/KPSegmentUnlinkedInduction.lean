import Langlands.Covering.KazhdanPatterson.KPSegmentNestedCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentTriplePeel
import Langlands.Covering.KazhdanPatterson.KPSegmentCommutationDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentWeakClassDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonBaseStatement

/-! # The induction on lengths for unlinked segments

Lapid and Mínguez prove their Lemma A.7 (for two segments) by induction on the sum of the
lengths; Kaplan, Lapid and Zou use the same argument for Proposition 7.4 when the segments are
not linked. Here the induction runs over weakly nested pairs `Δ₂ ⊆ Δ₁` of the same rank, for all
coefficient characters at once. The peeling of `KPProductCalculus.segmentsCommute_of_isWeaklyContainedIn`
reduces a nested pair to the near configurations, in which, after the offset `k`, `Δ₂ = [c, d]`
satisfies `a ≤ c + k ≤ a + 1` and `b - 1 ≤ d + k ≤ b` inside `Δ₁ = [a, b]`. These are treated as
follows.

* `Δ₂` has one member: `Δ₁` has at most three members. Equal one-member segments commute by the
  pair criterion; the other cases are the base cases `KPSegmentSingletonBaseStatement`.
* `c + k = a + 1` and `Δ₂` has at least two members: the three-block peeling of the first member
  of `Δ₂` (`KPProductCalculus.segmentsCommute_of_peelTriple`), with `Δ₁` as the second segment,
  reduces to `[c, c]` and `[c + 1, d]` inside `Δ₁`, of smaller total length.
* `c + k = a`, `d + k = b - 1`: the dual segments are in the previous configuration for the
  inverse coefficient character (`kpSegmentsCommute_of_contragredient`).
* `c + k = a`, `d + k = b` with at least two members: the equal-segments case of Lemma A.7, a
  hypothesis of the theorems here.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section Calculus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

variable (hn hA K H c D ε) in
/-- The induction hypothesis on lengths: whenever `Δ₂` is weakly contained in `Δ₁`
(`KPCuspidalSegment.IsWeaklyContainedIn`), both have the same rank and the sum of their lengths is
less than `m`, `Z(Δ₁)` and `Z(Δ₂)` commute (`KPSegmentsCommute`). -/
def KPNestedCommuteBelow (m : ℕ) : Prop :=
  ∀ Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
    Δ₁.val.length + Δ₂.val.length < m → Δ₂.val.rank = Δ₁.val.rank →
      Δ₂.IsWeaklyContainedIn Δ₁ → KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂

/-- The near configuration `c + k = a + 1`: let `Δ₂ = [c, d]_{ρ'}`, with at least two members, be
weakly contained with offset `k` in `Δ₁ = [a, b]_ρ`, of the same rank, with `c + k = a + 1`. If
weakly nested pairs of smaller total length commute, then `Z(Δ₁)` and `Z(Δ₂)` commute. -/
theorem KPProductCalculus.segmentsCommute_of_nearStart (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε) {m : ℕ}
    (ih : KPNestedCommuteBelow hn hA K H c D ε m)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (k : ℤ)
    (hm : Δ₁.val.length + Δ₂.val.length ≤ m) (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (hk : ∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)) (h2 : 2 ≤ Δ₂.val.length)
    (hs : Δ₂.val.start + k = Δ₁.val.start + 1)
    (he : Δ₂.val.start + k + Δ₂.val.length ≤ Δ₁.val.start + Δ₁.val.length) :
    KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  have hlen : 1 < Δ₂.val.length := by omega
  have hIs : (Δ₂.initial 1 Nat.one_pos).val.start = Δ₂.val.start := rfl
  have hIl : (Δ₂.initial 1 Nat.one_pos).val.length = 1 := rfl
  have hTs : (Δ₂.terminal 1 hlen).val.start = Δ₂.val.start + 1 := rfl
  have hTl : (Δ₂.terminal 1 hlen).val.length = Δ₂.val.length - 1 := rfl
  have h₁pos := Δ₁.val.length_pos
  refine (hcalc.segmentsCommute_of_peelTriple hcrit hfac hrev hhead hex Δ₂ Δ₁ hlen ?_ ?_ ?_
    ?_).symm
  · rw [Δ₂.memberWeakClass_eq_weakClassAt, Δ₁.memberWeakClass_eq_weakClassAt, hk]
    intro h
    have := Δ₁.weakClassAt_injective h
    omega
  · intro l
    rw [(Δ₂.terminal 1 hlen).memberWeakClass_eq_weakClassAt, Δ₁.memberWeakClass_eq_weakClassAt,
      Δ₂.weakClassAt_terminal, hk]
    intro h
    have := Δ₁.weakClassAt_injective h
    omega
  · have hlt : Δ₁.val.length + (Δ₂.initial 1 Nat.one_pos).val.length < m := by
      show Δ₁.val.length + 1 < m
      omega
    exact (ih Δ₁ (Δ₂.initial 1 Nat.one_pos) hlt hrank
      ⟨k, fun y => (Δ₂.weakClassAt_initial Nat.one_pos y).trans (hk y), by omega,
        by omega⟩).symm
  · have hlt : Δ₁.val.length + (Δ₂.terminal 1 hlen).val.length < m := by
      show Δ₁.val.length + (Δ₂.val.length - 1) < m
      omega
    exact (ih Δ₁ (Δ₂.terminal 1 hlen) hlt hrank
      ⟨k, fun y => (Δ₂.weakClassAt_terminal hlen y).trans (hk y), by omega, by omega⟩).symm

/-- The near configurations with `Δ₂` of one member, or with `c + k = a + 1`: let `Δ₂ = [c, d]_{ρ'}`
be weakly contained with offset `k` in `Δ₁ = [a, b]_ρ`, of the same rank, with
`a ≤ c + k ≤ a + 1` and `b - 1 ≤ d + k ≤ b`, and let `Δ₂` have one member or `c + k = a + 1`.
Given the base cases `hbase` (the content of `KPSegmentSingletonBaseStatement` for this family)
and the commutation of weakly nested pairs of smaller total length, `Z(Δ₁)` and `Z(Δ₂)`
commute. -/
theorem KPProductCalculus.segmentsCommute_of_near (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (hpair : KPCuspidalPairCriterionFor hn hA K H c D ε)
    (hcomm : KPIrreducibleProductCommutationFor hn hA K H c D ε)
    (hbase : ∀ (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
      (i : Fin Δ₁.val.shape.length), Δ₂.val.length = 1 →
      Δ₂.memberWeakClass 0 = Δ₁.memberWeakClass i →
      (Δ₁.val.length = 2 ∨ (Δ₁.val.length = 3 ∧ i.val = 1)) →
      KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂)
    {m : ℕ} (ih : KPNestedCommuteBelow hn hA K H c D ε m)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (k : ℤ)
    (hm : Δ₁.val.length + Δ₂.val.length ≤ m) (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (hk : ∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k))
    (h₁ : Δ₁.val.start ≤ Δ₂.val.start + k) (h₂ : Δ₂.val.start + k ≤ Δ₁.val.start + 1)
    (h₃ : Δ₁.val.start + Δ₁.val.length ≤ Δ₂.val.start + k + Δ₂.val.length + 1)
    (h₄ : Δ₂.val.start + k + Δ₂.val.length ≤ Δ₁.val.start + Δ₁.val.length)
    (hfirst : Δ₂.val.length = 1 ∨ Δ₂.val.start + k = Δ₁.val.start + 1) :
    KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  have h₁pos := Δ₁.val.length_pos
  have h₂pos := Δ₂.val.length_pos
  rcases (by omega : Δ₂.val.length = 1 ∨ 2 ≤ Δ₂.val.length) with hl | hl
  · rcases (by omega : Δ₁.val.length = 1 ∨ 2 ≤ Δ₁.val.length) with hl₁ | hl₁
    · refine hcalc.segmentsCommute_of_ne_adjacent_of_length_eq_one hpair hcomm hl₁ hl ?_ ?_
      · intro x hx h
        rw [hk] at h
        have := Δ₁.weakClassAt_injective h
        omega
      · intro x hx h
        rw [hk] at h
        have := Δ₁.weakClassAt_injective h
        omega
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ Δ₂.val.start + k - Δ₁.val.start)
      have hjl : j < Δ₁.val.length := by omega
      refine hbase Δ₁ Δ₂ ⟨j, hjl⟩ hl ?_ ?_
      · rw [Δ₂.memberWeakClass_eq_weakClassAt, Δ₁.memberWeakClass_eq_weakClassAt, hk]
        show Δ₁.weakClassAt (Δ₂.val.start + ((0 : ℕ) : ℤ) + k) =
          Δ₁.weakClassAt (Δ₁.val.start + (j : ℤ))
        congr 1
        omega
      · show Δ₁.val.length = 2 ∨ (Δ₁.val.length = 3 ∧ j = 1)
        omega
  · have hs : Δ₂.val.start + k = Δ₁.val.start + 1 := by omega
    exact hcalc.segmentsCommute_of_nearStart hcrit hfac hrev hhead hex ih Δ₁ Δ₂ k hm hrank hk
      hl hs h₄

end Calculus

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))

include hH hψ in
/-- For the Kazhdan–Patterson covers, the near configurations other than equal segments: given
the base cases `KPSegmentSingletonBaseStatement` and the commutation of weakly nested pairs of
smaller total length for every coefficient character, a near configuration
(`a ≤ c + k ≤ a + 1`, `b - 1 ≤ d + k ≤ b`) that is not one of equal segments with at least two
members commutes. The configuration `c + k = a`, `d + k = b - 1` passes to the dual segments. -/
theorem kpSegmentsCommute_of_near (hbase : KPSegmentSingletonBaseStatement.{u}) {m : ℕ}
    (ih : ∀ ε : FaithfulCoefficientCharacter (rootsOfUnity n F),
      KPNestedCommuteBelow hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
        m)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε) (k : ℤ)
    (hm : Δ₁.val.length + Δ₂.val.length ≤ m) (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (hk : ∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k))
    (h₁ : Δ₁.val.start ≤ Δ₂.val.start + k) (h₂ : Δ₂.val.start + k ≤ Δ₁.val.start + 1)
    (h₃ : Δ₁.val.start + Δ₁.val.length ≤ Δ₂.val.start + k + Δ₂.val.length + 1)
    (h₄ : Δ₂.val.start + k + Δ₂.val.length ≤ Δ₁.val.start + Δ₁.val.length)
    (hne : ¬ (Δ₂.val.start + k = Δ₁.val.start ∧ Δ₂.val.length = Δ₁.val.length ∧
      2 ≤ Δ₂.val.length)) :
    KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
      Δ₁ Δ₂ := by
  have hdual : Δ₂.val.start + k = Δ₁.val.start →
      Δ₂.val.start + k + Δ₂.val.length + 1 = Δ₁.val.start + Δ₁.val.length →
      2 ≤ Δ₂.val.length →
      KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
        Δ₁ Δ₂ := by
    intro hs he hl
    apply kpSegmentsCommute_of_contragredient hζ H hH hn hA c hc ψ hψ D ε
    have hs₁ : Δ₁.contragredient.val.start = 1 - Δ₁.val.start - Δ₁.val.length := rfl
    have hs₂ : Δ₂.contragredient.val.start = 1 - Δ₂.val.start - Δ₂.val.length := rfl
    have hl₁ : Δ₁.contragredient.val.length = Δ₁.val.length := rfl
    have hl₂ : Δ₂.contragredient.val.length = Δ₂.val.length := rfl
    exact (kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ
      D ε.inverse).segmentsCommute_of_nearStart
      (kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion F n hζ hn hA H hH
        c hc ψ hψ D ε.inverse)
      (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε.inverse)
      (kpSegmentSocleReversedHeadFor hζ H hH hn hA c hc ψ hψ D ε.inverse)
      (kpSegmentHeadSupportFor hζ H hH hn hA c hc ψ hψ D ε.inverse)
      (kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D ε.inverse) (ih ε.inverse)
      Δ₁.contragredient Δ₂.contragredient (-k) (by omega) hrank
      (KPCuspidalSegment.weakClassAt_contragredient_offset hk) (by omega) (by omega) (by omega)
  rcases (by omega : Δ₂.val.start + k = Δ₁.val.start + 1 ∨ Δ₂.val.start + k = Δ₁.val.start)
    with hs | hs
  · exact (kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ
      D ε).segmentsCommute_of_near
      (kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion F n hζ hn hA H hH
        c hc ψ hψ D ε)
      (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε)
      (kpSegmentSocleReversedHeadFor hζ H hH hn hA c hc ψ hψ D ε)
      (kpSegmentHeadSupportFor hζ H hH hn hA c hc ψ hψ D ε)
      (kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D ε)
      (kpCuspidalPairCriterionFor hζ H hH hn hA c hc ψ hψ D ε)
      (kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε)
      (hbase F n hζ hn hA H hH c hc ψ hψ D ε) (ih ε) Δ₁ Δ₂ k hm hrank hk h₁ h₂ h₃ h₄ (Or.inr hs)
  have h₂pos := Δ₂.val.length_pos
  rcases (by omega : Δ₂.val.length = 1 ∨ 2 ≤ Δ₂.val.length) with hl | hl
  · exact (kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ
      D ε).segmentsCommute_of_near
      (kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion F n hζ hn hA H hH
        c hc ψ hψ D ε)
      (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε)
      (kpSegmentSocleReversedHeadFor hζ H hH hn hA c hc ψ hψ D ε)
      (kpSegmentHeadSupportFor hζ H hH hn hA c hc ψ hψ D ε)
      (kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D ε)
      (kpCuspidalPairCriterionFor hζ H hH hn hA c hc ψ hψ D ε)
      (kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε)
      (hbase F n hζ hn hA H hH c hc ψ hψ D ε) (ih ε) Δ₁ Δ₂ k hm hrank hk h₁ h₂ h₃ h₄ (Or.inl hl)
  · exact hdual hs (by omega) hl

include hH hψ in
/-- For the Kazhdan–Patterson covers, weakly nested pairs of the same rank commute, given the
base cases `KPSegmentSingletonBaseStatement` and the equal-segments case `hequal` (for each
coefficient character, a pair of weakly equal segments with at least two members commutes when
weakly nested pairs of smaller total length commute). The proof is an induction on the total
length `m`, for all coefficient characters at once; each step is
`KPProductCalculus.segmentsCommute_of_isWeaklyContainedIn` with the near configurations from
`kpSegmentsCommute_of_near`. -/
theorem kpNestedCommuteBelow (hbase : KPSegmentSingletonBaseStatement.{u})
    (hequal : ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (m : ℕ),
      KPNestedCommuteBelow hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
        m →
      ∀ (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA
        (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε) (k : ℤ),
      Δ₁.val.length + Δ₂.val.length ≤ m → Δ₂.val.rank = Δ₁.val.rank →
      (∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)) →
      Δ₂.val.start + k = Δ₁.val.start → Δ₂.val.length = Δ₁.val.length → 2 ≤ Δ₂.val.length →
      KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
        Δ₁ Δ₂)
    (m : ℕ) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    KPNestedCommuteBelow hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
      m := by
  induction m generalizing ε with
  | zero =>
    intro Δ₁ Δ₂ hlt
    exact absurd hlt (Nat.not_lt_zero _)
  | succ m ih =>
    intro Δ₁ Δ₂ hlt hrank hcont
    rcases (by omega : Δ₁.val.length + Δ₂.val.length < m ∨
      Δ₁.val.length + Δ₂.val.length = m) with hlt | heq
    · exact ih ε Δ₁ Δ₂ hlt hrank hcont
    refine (kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ
      D ε).segmentsCommute_of_isWeaklyContainedIn
      (kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion F n hζ hn hA H hH
        c hc ψ hψ D ε)
      (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε)
      (kpSegmentSocleReversedHeadFor hζ H hH hn hA c hc ψ hψ D ε)
      (kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D ε)
      (fun Δ₁ Δ₂ hr hs => kpSegmentsCommute_of_areSeparated hζ H hH hn hA c hc ψ hψ D ε Δ₁ Δ₂ hr
        hs) Δ₁ Δ₂ ?_ hrank hcont
    intro Δ₁' k hlen hrank' hk h₁ h₂ h₃ h₄
    by_cases hne : Δ₂.val.start + k = Δ₁'.val.start ∧ Δ₂.val.length = Δ₁'.val.length ∧
      2 ≤ Δ₂.val.length
    · exact hequal ε m (ih ε) Δ₁' Δ₂ k (by omega) hrank' hk hne.1 hne.2.1 hne.2.2
    · exact kpSegmentsCommute_of_near hζ H hH hn hA c hc ψ hψ D hbase (m := m) ih ε Δ₁' Δ₂ k
        (by omega) hrank' hk h₁ h₂ h₃ h₄ hne

include hH hψ in
/-- For the Kazhdan–Patterson covers, cuspidal segments of the same rank that are not weakly
linked commute, given the base cases `KPSegmentSingletonBaseStatement` and the equal-segments
case `hequal` (as in `kpNestedCommuteBelow`). -/
theorem kpSegmentsCommute_of_not_isWeaklyLinked_of_base (hbase : KPSegmentSingletonBaseStatement.{u})
    (hequal : ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (m : ℕ),
      KPNestedCommuteBelow hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
        m →
      ∀ (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA
        (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε) (k : ℤ),
      Δ₁.val.length + Δ₂.val.length ≤ m → Δ₂.val.rank = Δ₁.val.rank →
      (∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)) →
      Δ₂.val.start + k = Δ₁.val.start → Δ₂.val.length = Δ₁.val.length → 2 ≤ Δ₂.val.length →
      KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
        Δ₁ Δ₂)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε)
    (hrank : Δ₂.val.rank = Δ₁.val.rank) (h : ¬ Δ₁.IsWeaklyLinked Δ₂) :
    KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
      Δ₁ Δ₂ := by
  rcases KPCuspidalSegment.areSeparated_or_contained_of_not_isWeaklyLinked_kp hζ H hH hn hA c hc
    ψ hψ D ε h with hs | hc' | hc'
  · exact kpSegmentsCommute_of_areSeparated hζ H hH hn hA c hc ψ hψ D ε Δ₁ Δ₂ hrank hs
  · exact kpNestedCommuteBelow hζ H hH hn hA c hc ψ hψ D hbase hequal _ ε Δ₁ Δ₂
      (Nat.lt_succ_self _) hrank hc'
  · exact (kpNestedCommuteBelow hζ H hH hn hA c hc ψ hψ D hbase hequal _ ε Δ₂ Δ₁
      (by omega : Δ₂.val.length + Δ₁.val.length < Δ₁.val.length + Δ₂.val.length + 1)
      hrank.symm hc').symm

end Family

end Langlands.KazhdanPatterson
