import Langlands.Covering.KazhdanPatterson.KPSegmentUnlinkedCases

/-! # Commutation of nested segments

Let `Δ₂ = [c, d]_{ρ'}` be weakly contained in `Δ₁ = [a, b]_ρ` with offset `k`
(`KPCuspidalSegment.IsWeaklyContainedIn`). If `c + k ≥ a + 2`, the first member `ρν_ρ^a` of `Δ₁`
is separated from `Δ₂` and `Δ₂` is weakly contained in `[a + 1, b]_ρ`; if `d + k ≤ b - 2`, the
last member is separated from `Δ₂` and `Δ₂` is weakly contained in `[a, b - 1]_ρ`. Peeling that
member reduces the commutation of `Z(Δ₁)` and `Z(Δ₂)` to a shorter segment; this is an induction
on length in the manner of Lapid and Mínguez, Lemma A.7, organized by these distances. The induction ends at the four configurations with `c + k ≤ a + 1` and
`d + k ≥ b - 1`, whose commutation is a hypothesis of the theorems here. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Distinct integer coordinates on the line of a cuspidal segment have distinct weak classes. -/
theorem KPCuspidalSegment.weakClassAt_injective (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Function.Injective Δ.weakClassAt := by
  intro x x' h
  have e := KPCuspidalSegment.start_add_eq_of_memberWeakClass_eq
    (Δ := Δ.interval x 1 Nat.one_pos) (Δ' := Δ.interval x' 1 Nat.one_pos) rfl rfl rfl
    (i := 0) (j := 0) h
  simp only [Nat.cast_zero, add_zero] at e
  exact e

/-- Under a weak containment with offset `k`, a coordinate `x` of the line of `Δ₁` is the weak
class of a coordinate `y` of the line of `Δ₂` only if `x = y + k`. -/
theorem KPCuspidalSegment.eq_add_of_weakClassAt_eq
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {k : ℤ}
    (hk : ∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)) {x y : ℤ}
    (h : Δ₂.weakClassAt y = Δ₁.weakClassAt x) : x = y + k :=
  (Δ₁.weakClassAt_injective ((hk y).symm.trans h)).symm

/-- If `Δ₂ = [c, d]_{ρ'}` is weakly contained in `Δ₁ = [a, b]_ρ` with offset `k` and
`c + k ≥ a + 2`, then `[a, a]_ρ` and `Δ₂` are separated. -/
theorem KPCuspidalSegment.areSeparated_initial_of_offset
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {k : ℤ}
    (hk : ∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k))
    (hstart : Δ₁.val.start + 2 ≤ Δ₂.val.start + k) :
    (Δ₁.initial 1 Nat.one_pos).AreSeparated Δ₂ := by
  have hs : (Δ₁.initial 1 Nat.one_pos).val.start = Δ₁.val.start := rfl
  have hl : (Δ₁.initial 1 Nat.one_pos).val.length = 1 := rfl
  refine ⟨fun x y hx hx' hy hy' he => ?_, fun x y hx hx' hy hy' he => ?_⟩
  · rw [KPCuspidalSegment.weakClassAt_initial] at he
    have := KPCuspidalSegment.eq_add_of_weakClassAt_eq hk he
    omega
  · rw [KPCuspidalSegment.weakClassAt_initial] at he
    have := KPCuspidalSegment.eq_add_of_weakClassAt_eq hk he.symm
    omega

/-- If `Δ₂ = [c, d]_{ρ'}` is weakly contained in `Δ₁ = [a, b]_ρ` with offset `k` and
`d + k ≤ b - 2`, then `[b, b]_ρ` and `Δ₂` are separated. -/
theorem KPCuspidalSegment.areSeparated_terminal_of_offset
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {k : ℤ}
    (hk : ∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)) {q : ℕ}
    (hqm : q < Δ₁.val.length) (hlast : Δ₁.val.length = q + 1)
    (hend : Δ₂.val.start + k + Δ₂.val.length + 2 ≤ Δ₁.val.start + Δ₁.val.length) :
    (Δ₁.terminal q hqm).AreSeparated Δ₂ := by
  have hs : (Δ₁.terminal q hqm).val.start = Δ₁.val.start + q := rfl
  have hl : (Δ₁.terminal q hqm).val.length = Δ₁.val.length - q := rfl
  refine ⟨fun x y hx hx' hy hy' he => ?_, fun x y hx hx' hy hy' he => ?_⟩
  · rw [KPCuspidalSegment.weakClassAt_terminal] at he
    have := KPCuspidalSegment.eq_add_of_weakClassAt_eq hk he
    omega
  · rw [KPCuspidalSegment.weakClassAt_terminal] at he
    have := KPCuspidalSegment.eq_add_of_weakClassAt_eq hk he.symm
    omega

/-- If `Δ₂ = [c, d]_{ρ'}` is weakly contained in `Δ₁ = [a, b]_ρ` with offset `k` and
`c + k ≥ a + 1`, no member of `Δ₂` has the weak class of `ρν_ρ^a`. -/
theorem KPCuspidalSegment.avoid_start_of_offset
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {k : ℤ}
    (hk : ∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k))
    (hstart : Δ₁.val.start + 1 ≤ Δ₂.val.start + k) :
    ∀ l : Fin Δ₂.val.shape.length, Δ₂.memberWeakClass l ≠ Δ₁.memberWeakClass 0 := by
  intro l he
  rw [KPCuspidalSegment.memberWeakClass_eq_weakClassAt,
    KPCuspidalSegment.memberWeakClass_eq_weakClassAt] at he
  have := KPCuspidalSegment.eq_add_of_weakClassAt_eq hk he
  omega

/-- If `Δ₂ = [c, d]_{ρ'}` is weakly contained in `Δ₁ = [a, b]_ρ` with offset `k` and
`d + k ≤ b - 1`, no member of `Δ₂` has the weak class of `ρν_ρ^b`. -/
theorem KPCuspidalSegment.avoid_end_of_offset
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {k : ℤ}
    (hk : ∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)) {q : ℕ}
    (hqm : q < Δ₁.val.length) (hlast : Δ₁.val.length = q + 1)
    (hend : Δ₂.val.start + k + Δ₂.val.length + 1 ≤ Δ₁.val.start + Δ₁.val.length) :
    ∀ l : Fin Δ₂.val.shape.length,
      Δ₂.memberWeakClass l ≠ (Δ₁.terminal q hqm).memberWeakClass 0 := by
  intro l he
  have hl : (l : ℕ) < Δ₂.val.length := l.isLt
  have hs : (Δ₁.terminal q hqm).val.start = Δ₁.val.start + q := rfl
  rw [KPCuspidalSegment.memberWeakClass_eq_weakClassAt,
    KPCuspidalSegment.memberWeakClass_eq_weakClassAt,
    KPCuspidalSegment.weakClassAt_terminal] at he
  have := KPCuspidalSegment.eq_add_of_weakClassAt_eq hk he
  omega

/-- Peeling the commutation of nested segments: let `Δ₂ = [c, d]_{ρ'}` be weakly contained in
`Δ₁ = [a, b]_ρ` with offset `k`, where both have the same rank. Assume that separated segments of
the same rank commute (`hsep`) and that `Z(Δ₁')` and `Z(Δ₂')` commute whenever `Δ₂' = [c', d']`
is weakly contained in `Δ₁' = [a', b']` with offset `k'`, `c' + k' ≤ a' + 1` and
`d' + k' ≥ b' - 1` (`hnear`). Then `Z(Δ₁)` and `Z(Δ₂)` commute. The proof is by induction on the
length of `Δ₁`: if `c + k ≥ a + 2`, the first member of `Δ₁` is peeled off
(`KPProductCalculus.segmentsCommute_of_peel`); if `d + k ≤ b - 2`, the last one
(`KPProductCalculus.segmentsCommute_of_peelEnd`). -/
theorem KPProductCalculus.segmentsCommute_of_isWeaklyContainedIn
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (hsep : ∀ Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
      Δ₂.val.rank = Δ₁.val.rank → Δ₁.AreSeparated Δ₂ → KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (hnear : ∀ (Δ₁' : KPCuspidalSegment.{u, u} hn hA K H c D ε) (k : ℤ),
      Δ₁'.val.length ≤ Δ₁.val.length →
      Δ₂.val.rank = Δ₁'.val.rank → (∀ y : ℤ, Δ₂.weakClassAt y = Δ₁'.weakClassAt (y + k)) →
      Δ₁'.val.start ≤ Δ₂.val.start + k → Δ₂.val.start + k ≤ Δ₁'.val.start + 1 →
      Δ₁'.val.start + Δ₁'.val.length ≤ Δ₂.val.start + k + Δ₂.val.length + 1 →
      Δ₂.val.start + k + Δ₂.val.length ≤ Δ₁'.val.start + Δ₁'.val.length →
      KPSegmentsCommute hn hA K H c D ε Δ₁' Δ₂)
    (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (hcont : Δ₂.IsWeaklyContainedIn Δ₁) : KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  suffices h : ∀ (m : ℕ) (Δ₁' : KPCuspidalSegment.{u, u} hn hA K H c D ε),
      Δ₁'.val.length = m → m ≤ Δ₁.val.length → Δ₂.val.rank = Δ₁'.val.rank →
      Δ₂.IsWeaklyContainedIn Δ₁' → KPSegmentsCommute hn hA K H c D ε Δ₁' Δ₂ from
    h _ Δ₁ rfl le_rfl hrank hcont
  clear hrank hcont
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Δ₁ hm hM hrank hcont
    obtain ⟨k, hk, h₁, h₂⟩ := hcont
    have h₂pos := Δ₂.val.length_pos
    by_cases hN₁ : Δ₁.val.start + 2 ≤ Δ₂.val.start + k
    · have hlen : 1 < Δ₁.val.length := by omega
      have hTs : (Δ₁.terminal 1 hlen).val.start = Δ₁.val.start + 1 := rfl
      have hTl : (Δ₁.terminal 1 hlen).val.length = Δ₁.val.length - 1 := rfl
      exact hcalc.segmentsCommute_of_peel hcrit hfac hrev hex Δ₁ Δ₂ hlen hrank
        (KPCuspidalSegment.avoid_start_of_offset hk (by omega))
        (hsep _ _ hrank (KPCuspidalSegment.areSeparated_initial_of_offset hk hN₁))
        (ih _ (by omega) _ rfl (by omega) hrank ⟨k, hk, by omega, by omega⟩)
    by_cases hN₂ : Δ₂.val.start + k + Δ₂.val.length + 2 ≤ Δ₁.val.start + Δ₁.val.length
    · have hq : 0 < Δ₁.val.length - 1 := by omega
      have hqm : Δ₁.val.length - 1 < Δ₁.val.length := by omega
      have hlast : Δ₁.val.length = Δ₁.val.length - 1 + 1 := by omega
      have hIs : (Δ₁.initial (Δ₁.val.length - 1) hq).val.start = Δ₁.val.start := rfl
      have hIl : (Δ₁.initial (Δ₁.val.length - 1) hq).val.length = Δ₁.val.length - 1 := rfl
      exact hcalc.segmentsCommute_of_peelEnd hcrit hfac hrev hex Δ₁ Δ₂ hq hqm hlast hrank
        (KPCuspidalSegment.avoid_end_of_offset hk hqm hlast (by omega))
        (ih _ (by omega) _ rfl (by omega) hrank ⟨k, hk, by omega, by omega⟩)
        (hsep _ _ hrank (KPCuspidalSegment.areSeparated_terminal_of_offset hk hqm hlast hN₂))
    exact hnear Δ₁ k (by omega) hrank hk h₁ (by omega) (by omega) h₂

/-- Commutation of segments that are not weakly linked: under uniqueness of reducibility
exponents, cuspidal segments of the same rank that are not weakly linked commute, provided
separated segments of the same rank commute (`hsep`) and the four near configurations of nested
segments commute (`hnear`, as in `KPProductCalculus.segmentsCommute_of_isWeaklyContainedIn`). -/
theorem KPProductCalculus.segmentsCommute_of_not_isWeaklyLinked
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hsep : ∀ Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
      Δ₂.val.rank = Δ₁.val.rank → Δ₁.AreSeparated Δ₂ → KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂)
    (hnear : ∀ (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (k : ℤ),
      Δ₂.val.rank = Δ₁.val.rank → (∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)) →
      Δ₁.val.start ≤ Δ₂.val.start + k → Δ₂.val.start + k ≤ Δ₁.val.start + 1 →
      Δ₁.val.start + Δ₁.val.length ≤ Δ₂.val.start + k + Δ₂.val.length + 1 →
      Δ₂.val.start + k + Δ₂.val.length ≤ Δ₁.val.start + Δ₁.val.length →
      KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (h : ¬ Δ₁.IsWeaklyLinked Δ₂) : KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  rcases KPCuspidalSegment.areSeparated_or_contained_of_not_isWeaklyLinked hUnique h with
    hs | hc | hc
  · exact hsep Δ₁ Δ₂ hrank hs
  · exact hcalc.segmentsCommute_of_isWeaklyContainedIn hcrit hfac hrev hex hsep Δ₁ Δ₂
      (fun Δ₁' k _ => hnear Δ₁' Δ₂ k) hrank hc
  · exact (hcalc.segmentsCommute_of_isWeaklyContainedIn hcrit hfac hrev hex hsep Δ₂ Δ₁
      (fun Δ₂' k _ => hnear Δ₂' Δ₁ k) hrank.symm hc).symm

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
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

include hH hψ in
/-- For the Kazhdan–Patterson covers, cuspidal segments of the same rank that are not weakly
linked commute, provided the four near configurations of nested segments commute (`hnear`, as in
`KPProductCalculus.segmentsCommute_of_isWeaklyContainedIn`). -/
theorem kpSegmentsCommute_of_not_isWeaklyLinked_of_near
    (hnear : ∀ (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA
        (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε) (k : ℤ),
      Δ₂.val.rank = Δ₁.val.rank → (∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)) →
      Δ₁.val.start ≤ Δ₂.val.start + k → Δ₂.val.start + k ≤ Δ₁.val.start + 1 →
      Δ₁.val.start + Δ₁.val.length ≤ Δ₂.val.start + k + Δ₂.val.length + 1 →
      Δ₂.val.start + k + Δ₂.val.length ≤ Δ₁.val.start + Δ₁.val.length →
      KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
        Δ₁ Δ₂)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε)
    (hrank : Δ₂.val.rank = Δ₁.val.rank) (h : ¬ Δ₁.IsWeaklyLinked Δ₂) :
    KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
      Δ₁ Δ₂ :=
  (kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ D
    ε).segmentsCommute_of_not_isWeaklyLinked
    (kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion F n hζ hn hA H hH c
      hc ψ hψ D ε)
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε)
    (kpSegmentSocleReversedHeadFor hζ H hH hn hA c hc ψ hψ D ε)
    (kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D ε)
    (kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε)
    (fun Δ₁ Δ₂ hr hs => kpSegmentsCommute_of_areSeparated hζ H hH hn hA c hc ψ hψ D ε Δ₁ Δ₂ hr hs)
    hnear Δ₁ Δ₂ hrank h

end Family

end Langlands.KazhdanPatterson
