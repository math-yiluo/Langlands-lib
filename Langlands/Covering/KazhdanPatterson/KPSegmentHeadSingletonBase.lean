import Langlands.Covering.KazhdanPatterson.KPSegmentHeadCommonSplitCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocle
import Langlands.Covering.KazhdanPatterson.KPMultisegmentEndpointOrder
import Langlands.Covering.KazhdanPatterson.KPSegmentRealRecenter

/-! # Reduction of cosocle commutation to small singleton pairs -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection projection_inl)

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

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

omit [NeZero n] in
private theorem weakEquiv_of_rankedWeakClass_eq
    {a b : ℕ} (hr : a = b) {X : 𝓡 a} {Y : 𝓡 b}
    (hX : letI := (D a).topology; X.obj.IsIrreducible)
    (hY : letI := (D b).topology; Y.obj.IsIrreducible)
    (h : kpWeakClassOf hn K H c D ε X hX = kpWeakClassOf hn K H c D ε Y hY) :
    letI := (D b).topology
    IsKPWeaklyEquivalent (inl (𝒢 b)) (projection (𝒢 b)) (D b).continuous_projection
      (projection_inl (𝒢 b)) n hn ε (Eq.ndrec (motive := fun r => 𝓡 r) X hr) Y := by
  subst b
  exact (kpWeakClassOf_eq_iff hX hY).mp h

omit [NeZero n] in
/-- Two singleton segments with the same weak member class are weakly equivalent.
Use their members as bases and coordinate zero in each presentation. -/
private theorem isWeaklyEquivalent_of_singleton_class_eq
    {A B : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (hA₁ : A.val.length = 1) (hB₁ : B.val.length = 1)
    (h : A.memberWeakClass 0 = B.memberWeakClass 0) : A.IsWeaklyEquivalent B := by
  let _ : NeZero n := ⟨fun e => hn ((congrArg (fun m : ℕ => (m : F)) e).trans Nat.cast_zero)⟩
  have hr : A.val.rank = B.val.rank :=
    congrArg (fun v : KPWeakClass hn K H c D ε => v.1) h
  have hw := weakEquiv_of_rankedWeakClass_eq (X := A.val.member 0) (Y := B.val.member 0) hr
    (KPSegment.member_isIrreducible A.val 0 A.property.1.1)
    (KPSegment.member_isIrreducible B.val 0 B.property.1.1) h
  exact A.isWeaklyEquivalent_of_first_members B hr (hA₁.trans hB₁.symm) hw

private theorem ndrec_roundTrip {M : ℕ → Sort*} {a b : ℕ} (e : a = b) (x : M a) :
    Eq.ndrec (motive := M) (Eq.ndrec (motive := M) x e) e.symm = x := by
  cases e
  rfl

set_option maxHeartbeats 800000 in
/-- Transport a common cosocle product along weak equivalence of the right
factor, keeping the outer character and the realizing representation fixed. -/
theorem KPSegmentHeadsCommute.of_weakEquivalent_right
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) {A B B' : Seg}
    (w : B.IsWeaklyEquivalent B') (hcomm : KPSegmentHeadsCommute hn hA K H c D ε A B') :
    KPSegmentHeadsCommute hn hA K H c D ε A B := by
  intro ωA ωB LA LB hLA hLB N hAB ω P hP
  have hAB' : A.val.degree + B'.val.degree = N :=
    (congrArg (A.val.degree + ·) w.degree_eq).symm.trans hAB
  have hLB' := (w.constituents hUnique ωB LB).2 hLB
  have hP' := IsKPInducedProduct.pair_transport A.val.degree_pos B'.val.degree_pos
    hAB' rfl w.degree_eq (rfl : N = N) rfl hP
  have hC := hcomm ωA (Eq.ndrec (motive := fun r => Char r) ωB w.degree_eq) LA
    (Eq.ndrec (motive := fun r => 𝓡 r) LB w.degree_eq) hLA hLB' hAB' ω P hP'
  have hBA : B.val.degree + A.val.degree = N := (Nat.add_comm _ _).trans hAB
  have hBack := IsKPInducedProduct.pair_transport B.val.degree_pos A.val.degree_pos hBA
    w.degree_eq.symm rfl (rfl : N = N) rfl hC.2.2
  exact ⟨hC.1, hP, ndrec_roundTrip (M := fun r => 𝓡 r) w.degree_eq LB ▸ hBack⟩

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

omit [NeZero n] in
/-- The small singleton cases for cosocle commutation are a length-two segment
with either endpoint and a length-three segment with its middle member. -/
def KPHeadSingletonBaseFor : Prop :=
  ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (A : Seg ε)
    (i : Fin A.val.length),
    (A.val.length = 2 ∨ (A.val.length = 3 ∧ i.val = 1)) →
    KPSegmentHeadsCommute hn hA K₀ H c D ε A (A.singletonAt i)

include hH hψ in
set_option maxHeartbeats 800000 in
private theorem headsCommute_of_aligned_singletons
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    {A B : Seg ε} (hA₁ : A.val.length = 1) (hB₁ : B.val.length = 1) {k : ℤ}
    (hk : ∀ y : ℤ, B.weakClassAt y = A.weakClassAt (y + k))
    (hs : B.val.start + k = A.val.start) :
    KPSegmentHeadsCommute hn hA K₀ H c D ε A B := by
  have hadjA (x : ℤ) (hx : x = A.val.start + 1 ∨ x = A.val.start + -1) :
      B.weakClassAt B.val.start ≠ A.weakClassAt x := by
    rw [hk, hs]
    intro he
    have := A.weakClassAt_injective he
    omega
  have hadjB (x : ℤ) (hx : x = B.val.start + 1 ∨ x = B.val.start + -1) :
      A.weakClassAt A.val.start ≠ B.weakClassAt x := by
    rw [hk]
    intro he
    have := A.weakClassAt_injective he
    omega
  have hZ : KPSegmentsCommute hn hA K₀ H c D ε A B :=
    hcalc.segmentsCommute_of_ne_adjacent_of_length_eq_one
      (kpCuspidalPairCriterionFor hζ H hH hn hA c hc ψ hψ D ε)
      (kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε)
      hA₁ hB₁ hadjA hadjB
  intro ωA ωB LA LB hLA hLB N hAB ω P hP
  have hBA : B.val.degree + A.val.degree = N := (Nat.add_comm _ _).trans hAB
  have hrev : KPSegmentHeadReversedSocleFor hn hA K₀ H c D ε :=
    kpSegmentHeadReversedSocleFor hζ H hH hn hA c hc ψ hψ D ε
  have hZA := (hrev A ωA LA hLA).isKPSegmentSocle_of_length_eq_one hA₁
  have hZB := (hrev B ωB LB hLB).isKPSegmentSocle_of_length_eq_one hB₁
  obtain ⟨Q, hQ⟩ := hcalc.exists_pair_swap A.val.degree_pos B.val.degree_pos hAB hBA
    hZA.isIrreducible hZB.isIrreducible hP
  obtain ⟨hirr, _, ⟨e⟩⟩ := hZ ωA ωB LA LB hZA hZB hAB hBA ω P Q hP hQ
  exact IsKPCommutingProduct.of_iso hP hQ hirr e

include hH hψ in
set_option maxHeartbeats 1000000 in
/-- The common cut covers every near case with a longer inner segment. For an
inner singleton, near containment leaves at most three outer members. -/
theorem kpNearNestedHeadCommuteFor_of_singletonBase
    (hbase : KPHeadSingletonBaseFor H hn hA c hc ψ D) :
    KPNearNestedHeadCommuteFor hn hA K₀ H c D := by
  intro m ih ε A B k hm hrank hk hlo hnearL hhi hnearR
  have hcalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c
    hc ψ hψ D ε
  by_cases hlenB : 1 < B.val.length
  · have hs : KPHeadCommonSplitCommuteFor H hn hA c hc ψ D ε :=
      kpHeadCommonSplitCommuteFor hζ H hH hn hA c hc ψ hψ D ε hcalc
        (kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion F n hζ hn hA H
          hH c hc ψ hψ D ε) (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε)
    exact hs (ih ε) A B hm hrank ⟨k, hk, hlo, hhi⟩ hlenB
  have hBpos := B.val.length_pos
  have hB₁ : B.val.length = 1 := by omega
  by_cases hA₁ : A.val.length = 1
  · exact headsCommute_of_aligned_singletons hζ H hH hn hA c hc ψ hψ D ε hcalc hA₁ hB₁
      hk (by omega)
  have hApos := A.val.length_pos
  let i : Fin A.val.length := ⟨Int.toNat (B.val.start + k - A.val.start), by omega⟩
  have hcoord : A.val.start + (i.val : ℤ) = B.val.start + k := by
    dsimp only [i]
    omega
  have hsmall : A.val.length = 2 ∨ (A.val.length = 3 ∧ i.val = 1) := by
    dsimp only [i]
    omega
  have hclass : B.memberWeakClass 0 = (A.singletonAt i).memberWeakClass 0 := by
    calc
      B.memberWeakClass 0 = B.weakClassAt B.val.start :=
        (B.memberWeakClass_eq_weakClassAt 0).trans (congrArg B.weakClassAt (add_zero _))
      _ = A.weakClassAt (B.val.start + k) := hk _
      _ = (A.singletonAt i).memberWeakClass 0 :=
        (congrArg A.weakClassAt hcoord).symm
  have w : B.IsWeaklyEquivalent (A.singletonAt i) :=
    isWeaklyEquivalent_of_singleton_class_eq hB₁ rfl hclass
  exact KPSegmentHeadsCommute.of_weakEquivalent_right
    (kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε) w (hbase ε A i hsmall)

end Family

end Langlands.KazhdanPatterson
