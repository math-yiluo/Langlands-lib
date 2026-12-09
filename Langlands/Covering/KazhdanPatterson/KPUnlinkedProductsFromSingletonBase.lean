import Langlands.Covering.KazhdanPatterson.KPSingletonClassProduct
import Langlands.Covering.KazhdanPatterson.KPSegmentDifferentRankCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentEqualCommutation

/-! # The unlinked-product reduction from the singleton base -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

/-- In the Hilbert-pairing family, each realized product of two cosocles of weakly
unlinked cuspidal segments is irreducible. -/
def KPUnlinkedHeadPairIrreducibilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K := fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    ∀ (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
      KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs
        (KPCuspidalSegment.IsHeadRepresentation
          (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε))

section Calculus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option maxHeartbeats 250000 in
private theorem hasIrreducibleUnlinkedPairs_socle_of_commute
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : ∀ Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
      ¬ Δ₁.IsWeaklyLinked Δ₂ → KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂) :
    KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs
      (KPCuspidalSegment.IsSocleRepresentation
        (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)) := by
  intro Δ₁ Δ₂ hUn Z₁ Z₂ h₁ h₂ N hN ω m τ hτ
  obtain ⟨ω₁, hZ₁⟩ := h₁
  obtain ⟨ω₂, hZ₂⟩ := h₂
  let B := BlockShape.ofPair Δ₁.val.degree Δ₂.val.degree Δ₁.val.degree_pos Δ₂.val.degree_pos hN
  let P : 𝓡 N := (kpNormalizedInduction (𝒢 N) (D N) hn ε B).obj τ
  have hP : IsKPInducedProduct hn hA K H c D ε B Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos hN Z₁ Z₂) ω P :=
    IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hτ
  have hN' : Δ₂.val.degree + Δ₁.val.degree = N :=
    (Nat.add_comm Δ₂.val.degree Δ₁.val.degree).trans hN
  have hw := KPProductCalculus.exists_pair_swap hcalc Δ₁.val.degree_pos Δ₂.val.degree_pos hN hN'
    (Δ₁.socle_isIrreducible ω₁ Z₁ hZ₁) (Δ₂.socle_isIrreducible ω₂ Z₂ hZ₂) hP
  exact (hcomm Δ₁ Δ₂ hUn ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ hN hN' ω P hw.choose hP hw.choose_spec).1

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
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "K₀" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "SocleChoice" => KPCuspidalSegment.IsSocleRepresentation
  (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D) (ε := ε)
local notation "HeadChoice" => KPCuspidalSegment.IsHeadRepresentation
  (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D) (ε := ε)

include hH hψ in
set_option maxHeartbeats 250000 in
/-- The singleton base supplies all weakly unlinked socle pairs through the
equal-rank induction and the different-rank commutation theorem. -/
theorem hasIrreducibleUnlinkedPairs_socle_of_singletonBase
    (hbase : KPSegmentSingletonBaseStatement.{u}) :
    KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs SocleChoice := by
  have hcalc : KPProductCalculus hn hA K₀ H c D ε :=
    kpProductCalculus kpProductAssociativity kpOneBlockProduct
    F n hζ hn hA H hH c hc ψ hψ D ε
  apply hasIrreducibleUnlinkedPairs_socle_of_commute hcalc
  intro Δ₁ Δ₂ hUn
  by_cases hr : Δ₂.val.rank = Δ₁.val.rank
  · exact kpSegmentsCommute_of_not_isWeaklyLinked_of_singletonBase
      hζ H hH hn hA c hc ψ hψ D hbase ε Δ₁ Δ₂ hr hUn
  · exact kpSegmentsCommute_of_rank_ne hζ H hH hn hA c hc ψ hψ D ε Δ₁ Δ₂ hr

include hH hψ in
set_option maxHeartbeats 220000 in
private theorem allRanks_of_unlinkedPairs_and_memberClass
    {R : KPSegmentRepresentationChoice hn hA K₀ H c D ε}
    (hR : R.IsCoherent) (hPair : R.HasIrreducibleUnlinkedPairs)
    (hSoclePair : KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs SocleChoice)
    (hSupport : ∀ Δ X, R Δ X →
      IsKPWeakCuspidalSupport hn hA K₀ H c D ε X Δ.weakSupportMultiset)
    {e : KPSegmentEndpoint} (hSplit : KPProductCalculus hn hA K₀ H c D ε → e.HasSplitMaps R)
    (hMember : KPProductCalculus hn hA K₀ H c D ε → R.HasSingletonMemberClass) (r : ℕ) :
    R.HasIrreducibleUnlinkedProductsAt r := by
  have hcalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct
    F n hζ hn hA H hH c hc ψ hψ D ε
  have hcomm := kpProductCommutationProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
    kpIrreducibleProductCommutation
  have hUnique : KPReducibilityExponentUnique hn hA K₀ H c D ε := fun {s} =>
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε (r := s)
  have hsupport := kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion
    F n hζ hn hA H hH c hc ψ hψ D ε
  have hLadder := hasKPCommonEndLadderTerminalProducts_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε hSoclePair
  have hPure := hLadder.hasIrreducibleSingletonClassProducts hcalc (hMember hcalc)
  exact KPSegmentRepresentationChoice.hasIrreducibleUnlinkedProductsAt_of_singleton_class
    hR hPair hcalc hcomm (kpWeakLinkOrientation_of_unique hUnique) hUnique hcalc.criterion hsupport
    hSupport (hSplit hcalc) hPure r

include hH hψ in
set_option maxHeartbeats 250000 in
/-- The singleton base for socles suffices for the socle products of all
pairwise weakly unlinked orderings. -/
theorem hasIrreducibleUnlinkedProductsAt_socle_of_singletonBase
    (hbase : KPSegmentSingletonBaseStatement.{u}) (r : ℕ) :
    KPSegmentRepresentationChoice.HasIrreducibleUnlinkedProductsAt SocleChoice r := by
  have hR := isCoherent_isSocleRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hPair := hasIrreducibleUnlinkedPairs_socle_of_singletonBase hζ H hH hn hA c hc ψ hψ D ε hbase
  refine allRanks_of_unlinkedPairs_and_memberClass hζ H hH hn hA c hc ψ hψ D ε hR hPair hPair ?_
    (e := .first) (fun hcalc => KPSegmentEndpoint.hasSplitMaps_first hcalc
      (kpSegmentSocleReversedHeadFor hζ H hH hn hA c hc ψ hψ D ε))
    KPProductCalculus.socleChoice_hasSingletonMemberClass r
  intro Δ X hX
  obtain ⟨ω, hZ⟩ := hX
  exact IsKPSegmentSocle.has_weakCuspidalSupport (K := K₀) Δ hZ

include hH hψ in
set_option maxHeartbeats 250000 in
private theorem hasIrreducibleUnlinkedProductsAt_head_of_singletonBase_and_headPairs
    (hbase : KPSegmentSingletonBaseStatement.{u})
    (hPair : KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs HeadChoice) (r : ℕ) :
    KPSegmentRepresentationChoice.HasIrreducibleUnlinkedProductsAt HeadChoice r := by
  have hR := isCoherent_isHeadRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hSoclePair :=
    hasIrreducibleUnlinkedPairs_socle_of_singletonBase hζ H hH hn hA c hc ψ hψ D ε hbase
  refine allRanks_of_unlinkedPairs_and_memberClass hζ H hH hn hA c hc ψ hψ D ε hR hPair hSoclePair ?_
    (e := .last) (fun hcalc => KPSegmentEndpoint.hasSplitMaps_last hcalc
      (kpSegmentHeadReversedSocleFor hζ H hH hn hA c hc ψ hψ D ε))
    KPProductCalculus.headChoice_hasSingletonMemberClass r
  intro Δ X hX
  obtain ⟨ω, hL⟩ := hX
  have hfac : KPTensorFactorsFor hn hA K₀ H c D ε := fun {s} =>
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε (r := s)
  exact IsKPSegmentHead.has_weakCuspidalSupport hζ H hH hn hA c hc ψ hψ D ε hfac Δ hL

end Family

set_option maxHeartbeats 250000 in
/-- The singleton base for socles and irreducibility of weakly unlinked cosocle
pairs imply the all-length unlinked-product statement. -/
theorem kpUnlinkedProductIrreducibility_of_singletonBase_and_headPairs
    (hbase : KPSegmentSingletonBaseStatement.{u}) (hHead : KPUnlinkedHeadPairIrreducibilityStatement.{u}) :
    KPUnlinkedProductIrreducibilityStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ
  dsimp only
  intro D ε r d hUn ω P hP
  rcases hP with hP | hP
  · exact hasIrreducibleUnlinkedProductsAt_socle_of_singletonBase hζ H hH hn hA c hc ψ hψ D ε
      hbase r d ω P hUn ((d.isSocleProduct_iff_isProductOf ω P).mp hP)
  · exact hasIrreducibleUnlinkedProductsAt_head_of_singletonBase_and_headPairs
      hζ H hH hn hA c hc ψ hψ D ε hbase (hHead F n hζ hn hA H hH c hc ψ hψ D ε)
      r d ω P hUn ((d.isCosocleProduct_iff_isProductOf ω P).mp hP)

end Langlands.KazhdanPatterson
