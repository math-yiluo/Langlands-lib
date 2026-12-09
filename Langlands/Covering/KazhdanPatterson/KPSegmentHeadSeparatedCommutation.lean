import Langlands.Covering.KazhdanPatterson.KPSegmentHeadPeeling
import Langlands.Covering.KazhdanPatterson.KPSegmentDifferentRankCommutation

/-! # Commutation of separated segment cosocles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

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

set_option hygiene false in
local notation "K₀" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K₀ H c D ε

omit [NeZero n] in
/-- Two segment cosocles commute whenever the segments are mutually separated,
including the case of distinct cuspidal ranks. -/
def KPSeparatedSegmentHeadsCommuteFor : Prop :=
  ∀ A B : Seg, A.AreSeparated B → KPSegmentHeadsCommute hn hA K₀ H c D ε A B

include hH hψ in
set_option maxHeartbeats 800000 in
private theorem headsCommute_of_singletons
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    {A B : Seg} (hA₁ : A.val.length = 1) (hB₁ : B.val.length = 1)
    (hsep : A.AreSeparated B) : KPSegmentHeadsCommute hn hA K₀ H c D ε A B := by
  intro ωA ωB LA LB hLA hLB N hAB ω P hP
  have hBA : B.val.degree + A.val.degree = N := (Nat.add_comm _ _).trans hAB
  have hrev : KPSegmentHeadReversedSocleFor hn hA K₀ H c D ε :=
    kpSegmentHeadReversedSocleFor hζ H hH hn hA c hc ψ hψ D ε
  have hZA := (hrev A ωA LA hLA).isKPSegmentSocle_of_length_eq_one hA₁
  have hZB := (hrev B ωB LB hLB).isKPSegmentSocle_of_length_eq_one hB₁
  obtain ⟨Q, hQ⟩ := hcalc.exists_pair_swap A.val.degree_pos B.val.degree_pos hAB hBA
    hZA.isIrreducible hZB.isIrreducible hP
  have hcomm : KPSegmentsCommute hn hA K₀ H c D ε A B :=
    hcalc.segmentsCommute_of_length_eq_one
      (kpCuspidalPairCriterionFor hζ H hH hn hA c hc ψ hψ D ε)
      (kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε) hA₁ hB₁ hsep
  obtain ⟨hirr, _, ⟨e⟩⟩ := hcomm ωA ωB LA LB hZA hZB hAB hBA ω P Q hP hQ
  exact IsKPCommutingProduct.of_iso hP hQ hirr e

include hH hψ in
set_option maxHeartbeats 1000000 in
/-- Separation persists under initial and terminal truncation, so the singleton
step can be iterated until both cosocles are one-member cosocles. -/
theorem kpSeparatedSegmentHeadsCommuteFor :
    KPSeparatedSegmentHeadsCommuteFor H hn hA c hc ψ D ε := by
  have hcalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c
    hc ψ hψ D ε
  have hcrit := kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion F n hζ
    hn hA H hH c hc ψ hψ D ε
  have hfac : KPTensorFactorsFor hn hA K₀ H c D ε :=
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε
  have hpeel : KPHeadPeelingFor H hn hA c hc ψ D ε :=
    kpHeadPeelingFor hζ H hH hn hA c hc ψ hψ D ε hcalc hcrit hfac
  suffices h : ∀ m (A B : Seg), A.val.length + B.val.length = m →
      A.AreSeparated B → KPSegmentHeadsCommute hn hA K₀ H c D ε A B by
    intro A B hsep
    exact h _ A B rfl hsep
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A B hm hsep
    have hApos := A.val.length_pos
    have hBpos := B.val.length_pos
    by_cases hA₁ : 1 < A.val.length
    · have hI : (A.initial 1 Nat.one_pos).val.length = 1 := rfl
      have hT : (A.terminal 1 hA₁).val.length = A.val.length - 1 := rfl
      exact hpeel A B hA₁ hsep.1.avoid_start
        (ih _ (by omega) _ _ rfl (hsep.initial Nat.one_pos (by omega)))
        (ih _ (by omega) _ _ rfl (hsep.terminal hA₁))
    · by_cases hB₁ : 1 < B.val.length
      · have hI : (B.initial 1 Nat.one_pos).val.length = 1 := rfl
        have hT : (B.terminal 1 hB₁).val.length = B.val.length - 1 := rfl
        have hBA := hpeel B A hB₁ hsep.2.avoid_start
          (ih _ (by omega) _ _ rfl (hsep.symm.initial Nat.one_pos (by omega)))
          (ih _ (by omega) _ _ rfl (hsep.symm.terminal hB₁))
        exact KPSegmentHeadsCommute.symm hcalc hBA
      · exact headsCommute_of_singletons hζ H hH hn hA c hc ψ hψ D ε hcalc
          (by omega) (by omega) hsep

include hH hψ in
/-- Distinct cuspidal ranks force separation of the two cuspidal lines. -/
theorem kpSegmentHeadsCommute_of_rank_ne (A B : Seg) (hrank : B.val.rank ≠ A.val.rank) :
    KPSegmentHeadsCommute hn hA K₀ H c D ε A B := by
  have hsep : A.AreSeparated B :=
    ⟨fun _ _ _ _ _ _ => KPCuspidalSegment.weakClassAt_ne_of_rank_ne hrank _ _,
      fun _ _ _ _ _ _ => KPCuspidalSegment.weakClassAt_ne_of_rank_ne (Ne.symm hrank) _ _⟩
  have h : KPSeparatedSegmentHeadsCommuteFor H hn hA c hc ψ D ε :=
    kpSeparatedSegmentHeadsCommuteFor hζ H hH hn hA c hc ψ hψ D ε
  exact h A B hsep

end Langlands.KazhdanPatterson
