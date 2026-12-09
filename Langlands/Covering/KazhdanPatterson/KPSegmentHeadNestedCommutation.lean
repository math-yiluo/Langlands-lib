import Langlands.Covering.KazhdanPatterson.KPSegmentHeadSeparatedCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentNestedCommutation

/-! # Reduction of nested cosocle commutation to near intervals -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

variable (hn hA K H c D ε) in
omit [NeZero n] in
/-- Nested pairs of smaller total length commute. The outer segment is the
first factor in the commutation proposition. -/
def KPNestedHeadCommuteBelow (m : ℕ) : Prop :=
  ∀ A B : Seg, A.val.length + B.val.length < m → B.val.rank = A.val.rank →
    B.IsWeaklyContainedIn A → KPSegmentHeadsCommute hn hA K H c D ε A B

variable (hn hA K H c D) in
omit [NeZero n] in
/-- For a weakly nested pair whose two ends differ by at most one position,
commutation follows from commutation of all smaller weakly nested pairs. -/
def KPNearNestedHeadCommuteFor : Prop :=
  ∀ m : ℕ, (∀ ε : FaithfulCoefficientCharacter (rootsOfUnity n F),
    KPNestedHeadCommuteBelow hn hA K H c D ε m) →
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (A B : KPCuspidalSegment.{u, u} hn hA K H c D ε) (k : ℤ),
      A.val.length + B.val.length = m → B.val.rank = A.val.rank →
      (∀ y : ℤ, B.weakClassAt y = A.weakClassAt (y + k)) →
      A.val.start ≤ B.val.start + k → B.val.start + k ≤ A.val.start + 1 →
      B.val.start + k + B.val.length ≤ A.val.start + A.val.length →
      A.val.start + A.val.length ≤ B.val.start + k + B.val.length + 1 →
      KPSegmentHeadsCommute hn hA K H c D ε A B

end Generic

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

set_option hygiene false in
local notation "K₀" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0

set_option hygiene false in
local notation "Seg" ε:max => KPCuspidalSegment.{u, u} hn hA K₀ H c D ε

include hH hψ in
set_option maxHeartbeats 1500000 in
/-- If either gap is at least two, remove the corresponding end member of
the outer segment and use the smaller nested pair. -/
theorem kpNestedSegmentHeadsCommuteFor_of_near
    (hnear : KPNearNestedHeadCommuteFor hn hA K₀ H c D)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    KPNestedSegmentHeadsCommuteFor hn hA K₀ H c D ε := by
  have hcalc (δ : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPProductCalculus hn hA K₀ H c D δ :=
    kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ D δ
  have hcrit (δ : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPJacquetInductionSupportCriterionFor hn hA K₀ H c D δ :=
    kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion F n hζ hn hA H
      hH c hc ψ hψ D δ
  have hfac (δ : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPTensorFactorsFor hn hA K₀ H c D δ :=
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D δ
  have hpeel (δ : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPHeadPeelingFor H hn hA c hc ψ D δ :=
    kpHeadPeelingFor hζ H hH hn hA c hc ψ hψ D δ (hcalc δ) (hcrit δ) (hfac δ)
  have hterminal (δ : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPHeadTerminalPeelingFor H hn hA c hc ψ D δ :=
    kpHeadTerminalPeelingFor hζ H hH hn hA c hc ψ hψ D δ (hcalc δ) (hcrit δ) (hfac δ)
  have hsep (δ : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPSeparatedSegmentHeadsCommuteFor H hn hA c hc ψ D δ :=
    kpSeparatedSegmentHeadsCommuteFor hζ H hH hn hA c hc ψ hψ D δ
  suffices h : ∀ m (δ : FaithfulCoefficientCharacter (rootsOfUnity n F)) (A B : Seg δ),
      A.val.length + B.val.length = m → B.val.rank = A.val.rank → B.IsWeaklyContainedIn A →
      KPSegmentHeadsCommute hn hA K₀ H c D δ A B by
    intro A B hrank hcontain
    exact KPSegmentHeadsCommute.symm (hcalc ε) (h _ ε A B rfl hrank hcontain)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hbelow (δ : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
        KPNestedHeadCommuteBelow hn hA K₀ H c D δ m := by
      intro A B hm hrank hcontain
      exact ih _ hm δ A B rfl hrank hcontain
    intro δ A B hm hrank hcontain
    obtain ⟨k, hk, hstart, hend⟩ := hcontain
    by_cases hleft : A.val.start + 2 ≤ B.val.start + k
    · have hBpos := B.val.length_pos
      have hlen : 1 < A.val.length := by omega
      have hTs : (A.terminal 1 hlen).val.start = A.val.start + 1 := rfl
      have hTl : (A.terminal 1 hlen).val.length = A.val.length - 1 := rfl
      exact hpeel δ A B hlen (KPCuspidalSegment.avoid_start_of_offset hk (by omega))
        (hsep δ _ _ (KPCuspidalSegment.areSeparated_initial_of_offset hk hleft))
        (hbelow δ _ _ (by omega) hrank ⟨k, hk, by omega, by omega⟩)
    by_cases hright : B.val.start + k + B.val.length + 2 ≤ A.val.start + A.val.length
    · have hBpos := B.val.length_pos
      have hq : 0 < A.val.length - 1 := by omega
      have hqm : A.val.length - 1 < A.val.length := by omega
      have hlast : A.val.length = A.val.length - 1 + 1 := by omega
      have hIs : (A.initial (A.val.length - 1) hq).val.start = A.val.start := rfl
      have hIl : (A.initial (A.val.length - 1) hq).val.length = A.val.length - 1 := rfl
      exact hterminal δ A B _ hq hqm hlast
        (KPCuspidalSegment.avoid_end_of_offset hk hqm hlast (by omega))
        (hbelow δ _ _ (by omega) hrank ⟨k, hk, by omega, by omega⟩)
        (hsep δ _ _ (KPCuspidalSegment.areSeparated_terminal_of_offset hk hqm hlast hright))
    exact hnear m hbelow δ A B k hm hrank hk hstart (by omega) hend (by omega)

include hH hψ in
set_option maxHeartbeats 600000 in
/-- The weakly unlinked cosocle product criterion follows from the near
nested cases. -/
theorem kpSegmentHeadsCommute_of_not_isWeaklyLinked_of_near
    (hnear : KPNearNestedHeadCommuteFor hn hA K₀ H c D)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (A B : Seg ε) (hunlinked : ¬ A.IsWeaklyLinked B) :
    KPSegmentHeadsCommute hn hA K₀ H c D ε A B := by
  by_cases hrank : B.val.rank = A.val.rank
  · have hnest : KPNestedSegmentHeadsCommuteFor hn hA K₀ H c D ε :=
      kpNestedSegmentHeadsCommuteFor_of_near hζ H hH hn hA c hc ψ hψ D hnear ε
    rcases KPCuspidalSegment.areSeparated_or_contained_of_not_isWeaklyLinked_kp
      hζ H hH hn hA c hc ψ hψ D ε hunlinked with hsep | hB | hA'
    · have h : KPSeparatedSegmentHeadsCommuteFor H hn hA c hc ψ D ε :=
        kpSeparatedSegmentHeadsCommuteFor hζ H hH hn hA c hc ψ hψ D ε
      exact h A B hsep
    · exact KPSegmentHeadsCommute.symm
        (kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ D ε)
        (hnest A B hrank hB)
    · exact hnest B A hrank.symm hA'
  · exact kpSegmentHeadsCommute_of_rank_ne hζ H hH hn hA c hc ψ hψ D ε A B hrank

end Family

end Langlands.KazhdanPatterson
