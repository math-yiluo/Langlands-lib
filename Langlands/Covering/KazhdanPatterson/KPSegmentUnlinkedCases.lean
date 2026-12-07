import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonCommutation
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWeakLabels
import Langlands.Covering.KazhdanPatterson.KPSegmentIntervalSupport
import Langlands.Covering.KazhdanPatterson.KPMultisegmentHilbertFamily
import Langlands.Covering.KazhdanPatterson.KPProductAssociativityProof
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof
import Langlands.Covering.KazhdanPatterson.KPJacquetInductionSupportCriterionProof

/-! # Unlinked segments are separated or nested on one line -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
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

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
/-- Genuine smooth representations of the cover of `GL_s(F)`. -/
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
/-- The real determinant twist `π ↦ π ν ^ t` of genuine representations of the cover of
`GL_s(F)`, as a functor indexed by `t`. -/
local notation "𝒯[" s "]" => (letI := (D s).topology; kpRealPowerTwist (inl (𝒢 s))
  (projection (𝒢 s)) (D s).continuous_projection (projection_inl (𝒢 s)) ε)

omit [NeZero n] in
/-- Under uniqueness of reducibility exponents, irreducible representations with the same weak
class have the same reducibility exponent. -/
theorem KPReducibilityExponentUnique.eq_of_kpWeakClassOf_eq
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) {a b : ℕ} {ha : 0 < a}
    {hb : 0 < b} {x : 𝓡 a} {y : 𝓡 b} {hx : letI := (D a).topology; x.obj.IsIrreducible}
    {hy : letI := (D b).topology; y.obj.IsIrreducible} {s t : ℝ}
    (hs : IsKPReducibilityExponent hn hA K H c D ε ha x s)
    (ht : IsKPReducibilityExponent hn hA K H c D ε hb y t)
    (h : kpWeakClassOf hn K H c D ε x hx = kpWeakClassOf hn K H c D ε y hy) : s = t := by
  obtain rfl := kpWeakClassOf_rank_eq h
  exact hUnique ha hy (hs.of_weakEquivalence ((kpWeakClassOf_eq_iff hx hy).mp h)) ht

omit [NeZero n] in
/-- One coincidence of weak classes between the lines of two cuspidal segments propagates
along the lines: if `Δ₂.weakClassAt y = Δ₁.weakClassAt x`, then
`Δ₂.weakClassAt (y + t) = Δ₁.weakClassAt (x + t)` for every integer `t`. -/
theorem KPCuspidalSegment.weakClassAt_add_of_eq
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {x y : ℤ}
    (h : Δ₂.weakClassAt y = Δ₁.weakClassAt x) (t : ℤ) :
    Δ₂.weakClassAt (y + t) = Δ₁.weakClassAt (x + t) := by
  have hexp : Δ₂.val.exponent = Δ₁.val.exponent :=
    hUnique.eq_of_kpWeakClassOf_eq
      ((Δ₂.interval y 1 Nat.one_pos).property.2.realPowerTwist
        (Δ₂.val.exponent * ((y : ℝ) + ((0 : ℕ) : ℝ))))
      ((Δ₁.interval x 1 Nat.one_pos).property.2.realPowerTwist
        (Δ₁.val.exponent * ((x : ℝ) + ((0 : ℕ) : ℝ)))) h
  have hm₂ := KPSegment.member_isIrreducible (Δ₂.interval y 1 Nat.one_pos).val 0
    Δ₂.property.1.1
  have hm₁ := KPSegment.member_isIrreducible (Δ₁.interval x 1 Nat.one_pos).val 0
    Δ₁.property.1.1
  have hirr₂ : letI := (D Δ₂.val.rank).topology
      ((𝒯[Δ₂.val.rank] (Δ₂.val.exponent * t)).obj
        ((Δ₂.interval y 1 Nat.one_pos).val.member 0)).obj.IsIrreducible := by
    let := (D Δ₂.val.rank).topology
    exact (kpRealPowerTwist_isIrreducible_iff _ _ _ _ _ _ _).mpr hm₂
  have hirr₁ : letI := (D Δ₁.val.rank).topology
      ((𝒯[Δ₁.val.rank] (Δ₂.val.exponent * t)).obj
        ((Δ₁.interval x 1 Nat.one_pos).val.member 0)).obj.IsIrreducible := by
    let := (D Δ₁.val.rank).topology
    exact (kpRealPowerTwist_isIrreducible_iff _ _ _ _ _ _ _).mpr hm₁
  have e₂ := (Δ₂.interval y 1 Nat.one_pos).kpWeakClassOf_twist_member_zero t rfl hirr₂
  have e₁ := (Δ₁.interval x 1 Nat.one_pos).kpWeakClassOf_twist_member_zero t
    (by rw [hexp]; rfl) hirr₁
  have hc := kpWeakClassOf_realPowerTwist_congr h (Δ₂.val.exponent * t) hirr₂ hirr₁
  exact e₂.symm.trans (hc.trans e₁)

/-- `Δ₂` is weakly contained in `Δ₁`: for some integer offset `k`, every coordinate `y` of the
line of `Δ₂` has the weak class of the coordinate `y + k` of the line of `Δ₁`, and the shifted
interval `[c + k, d + k]` of `Δ₂ = [c, d]_{ρ'}` lies in the interval `[a, b]` of
`Δ₁ = [a, b]_ρ`. -/
def KPCuspidalSegment.IsWeaklyContainedIn (Δ₂ Δ₁ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Prop :=
  ∃ k : ℤ, (∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)) ∧
    Δ₁.val.start ≤ Δ₂.val.start + k ∧
    Δ₂.val.start + k + Δ₂.val.length ≤ Δ₁.val.start + Δ₁.val.length

/-- Two segments on the line of `Δ₂` whose intervals overlap or are adjacent, and neither of
which contains the other, are linked. -/
theorem KPCuspidalSegment.isLinked_interval (Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (p : ℤ) (l : ℕ) (hl : 0 < l)
    (htouch₁ : Δ₂.val.start ≤ p + l) (htouch₂ : p ≤ Δ₂.val.start + Δ₂.val.length)
    (hn₁ : ¬ (p ≤ Δ₂.val.start ∧ Δ₂.val.start + Δ₂.val.length ≤ p + l))
    (hn₂ : ¬ (Δ₂.val.start ≤ p ∧ p + l ≤ Δ₂.val.start + Δ₂.val.length)) :
    (Δ₂.interval p l hl).IsLinked Δ₂ := by
  have h₁ := Δ₂.interval_support_eq_image_Ico p l hl
  have h₂ := Δ₂.support_eq_image_Ico
  have hpos := Δ₂.val.length_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [h₁, h₂, Set.image_subset_image_iff Δ₂.lineClass_injective,
      Set.Ico_subset_Ico_iff (by omega)]
    omega
  · rw [h₁, h₂, Set.image_subset_image_iff Δ₂.lineClass_injective,
      Set.Ico_subset_Ico_iff (by omega)]
    omega
  · by_cases hpq : p ≤ Δ₂.val.start
    · refine ⟨Δ₂.interval p (Δ₂.val.start + (Δ₂.val.length : ℤ) - p).toNat (by omega), ?_⟩
      exact Δ₂.interval_support_union hl Δ₂.val.length_pos hpq (by omega) htouch₁
    · refine ⟨Δ₂.interval Δ₂.val.start (p + (l : ℤ) - Δ₂.val.start).toNat (by omega), ?_⟩
      rw [Set.union_comm]
      exact Δ₂.interval_support_union Δ₂.val.length_pos hl (by omega) (by omega) htouch₂

/-- If a point of `Δ₂ = [c, d]_{ρ'}` has the weak class of a point of `Δ₁ = [a, b]_ρ` or of one
of its neighbours `a - 1`, `b + 1`, then `Δ₁` and `Δ₂` are weakly linked or one is weakly
contained in the other. -/
theorem KPCuspidalSegment.isWeaklyLinked_or_contained_of_eq
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {x y : ℤ}
    (h : Δ₂.weakClassAt y = Δ₁.weakClassAt x)
    (htouch₁ : Δ₂.val.start + (x - y) ≤ Δ₁.val.start + Δ₁.val.length)
    (htouch₂ : Δ₁.val.start ≤ Δ₂.val.start + (x - y) + Δ₂.val.length) :
    Δ₁.IsWeaklyLinked Δ₂ ∨ Δ₂.IsWeaklyContainedIn Δ₁ ∨ Δ₁.IsWeaklyContainedIn Δ₂ := by
  have hk : ∀ z : ℤ, Δ₂.weakClassAt z = Δ₁.weakClassAt (z + (x - y)) := by
    intro z
    have := KPCuspidalSegment.weakClassAt_add_of_eq hUnique h (z - y)
    rwa [show y + (z - y) = z by ring, show x + (z - y) = z + (x - y) by ring] at this
  by_cases hc₁ : Δ₁.val.start ≤ Δ₂.val.start + (x - y) ∧
      Δ₂.val.start + (x - y) + Δ₂.val.length ≤ Δ₁.val.start + Δ₁.val.length
  · exact Or.inr (Or.inl ⟨x - y, hk, hc₁⟩)
  by_cases hc₂ : Δ₂.val.start + (x - y) ≤ Δ₁.val.start ∧
      Δ₁.val.start + Δ₁.val.length ≤ Δ₂.val.start + (x - y) + Δ₂.val.length
  · refine Or.inr (Or.inr ⟨-(x - y), fun z => ?_, by omega, by omega⟩)
    have := hk (z + -(x - y))
    rw [show z + -(x - y) + (x - y) = z by ring] at this
    exact this.symm
  left
  have hl := Δ₁.val.length_pos
  refine ⟨Δ₂.interval (Δ₁.val.start - (x - y)) Δ₁.val.length hl, ?_, ?_⟩
  · refine (KPCuspidalSegment.weakLabel_eq_iff
      (fun Δ Δ' hr hw => hUnique.exponent_eq_of_isBaseWeaklyEquivalent Δ Δ' hr hw) _ _).mp ?_
    refine Prod.ext rfl ?_
    change Δ₁.memberWeakClass 0 =
      (Δ₂.interval (Δ₁.val.start - (x - y)) Δ₁.val.length hl).memberWeakClass 0
    have e₁ := Δ₁.memberWeakClass_eq_weakClassAt 0
    have e₂ := (Δ₂.interval (Δ₁.val.start - (x - y)) Δ₁.val.length hl).memberWeakClass_eq_weakClassAt 0
    simp only [Nat.cast_zero, add_zero] at e₁ e₂
    rw [e₁, e₂]
    have := hk (Δ₁.val.start - (x - y))
    rw [show Δ₁.val.start - (x - y) + (x - y) = Δ₁.val.start by ring] at this
    exact this.symm
  · exact Δ₂.isLinked_interval _ _ hl (by omega) (by omega) (by omega) (by omega)

/-- Kaplan, Lapid and Zou, §7.1: two cuspidal segments that are not weakly linked are
separated, or one is weakly contained in the other. -/
theorem KPCuspidalSegment.areSeparated_or_contained_of_not_isWeaklyLinked
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : ¬ Δ₁.IsWeaklyLinked Δ₂) :
    Δ₁.AreSeparated Δ₂ ∨ Δ₂.IsWeaklyContainedIn Δ₁ ∨ Δ₁.IsWeaklyContainedIn Δ₂ := by
  by_cases hsep : Δ₁.AreSeparated Δ₂
  · exact Or.inl hsep
  right
  have hl₁ := Δ₁.val.length_pos
  have hl₂ := Δ₂.val.length_pos
  have key : ∀ x y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt x →
      Δ₂.val.start + (x - y) ≤ Δ₁.val.start + Δ₁.val.length →
      Δ₁.val.start ≤ Δ₂.val.start + (x - y) + Δ₂.val.length →
      Δ₂.IsWeaklyContainedIn Δ₁ ∨ Δ₁.IsWeaklyContainedIn Δ₂ := by
    intro x y hxy h₁ h₂
    rcases KPCuspidalSegment.isWeaklyLinked_or_contained_of_eq hUnique hxy h₁ h₂ with hw | hc
    · exact absurd hw h
    · exact hc
  by_cases hs₁ : Δ₁.IsSeparatedFrom Δ₂
  · have hs₂ : ¬ Δ₂.IsSeparatedFrom Δ₁ := fun hs₂ => hsep ⟨hs₁, hs₂⟩
    simp only [KPCuspidalSegment.IsSeparatedFrom, not_forall, not_not] at hs₂
    obtain ⟨x, y, hx₁, hx₂, hy₁, hy₂, hxy⟩ := hs₂
    exact key y x hxy.symm (by omega) (by omega)
  · simp only [KPCuspidalSegment.IsSeparatedFrom, not_forall, not_not] at hs₁
    obtain ⟨x, y, hx₁, hx₂, hy₁, hy₂, hxy⟩ := hs₁
    exact key x y hxy (by omega) (by omega)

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
/-- For the Kazhdan–Patterson covers, cuspidal segments that are not weakly linked are separated,
or one is weakly contained in the other. -/
theorem KPCuspidalSegment.areSeparated_or_contained_of_not_isWeaklyLinked_kp
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε} (h : ¬ Δ₁.IsWeaklyLinked Δ₂) :
    Δ₁.AreSeparated Δ₂ ∨ Δ₂.IsWeaklyContainedIn Δ₁ ∨ Δ₁.IsWeaklyContainedIn Δ₂ :=
  KPCuspidalSegment.areSeparated_or_contained_of_not_isWeaklyLinked
    (kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε) h

include hH hψ in
/-- For the Kazhdan–Patterson covers, separated cuspidal segments of the same rank commute:
products of `Z(Δ₁)` and `Z(Δ₂)` in either order at the same central character are irreducible
and isomorphic. -/
theorem kpSegmentsCommute_of_areSeparated
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε)
    (hrank : Δ₂.val.rank = Δ₁.val.rank) (hsep : Δ₁.AreSeparated Δ₂) :
    KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε Δ₁ Δ₂ :=
  (kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ D
    ε).segmentsCommute_of_areSeparated_of_pairCriterion
    (kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion F n hζ hn hA H hH c
      hc ψ hψ D ε)
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε)
    (kpSegmentSocleReversedHeadFor hζ H hH hn hA c hc ψ hψ D ε)
    (kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D ε)
    (kpCuspidalPairCriterionFor hζ H hH hn hA c hc ψ hψ D ε)
    (kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε)
    Δ₁ Δ₂ hrank hsep

end Family

end Langlands.KazhdanPatterson
