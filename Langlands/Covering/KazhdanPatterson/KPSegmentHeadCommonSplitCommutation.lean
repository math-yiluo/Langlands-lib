import Langlands.Covering.KazhdanPatterson.KPSegmentHeadNestedCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentEqualCommutation
import Langlands.Covering.KazhdanPatterson.KPTripleSupportDisjointLast

/-! # A common cut for nested segment cosocles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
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
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K₀ s) (determinantTwist H c)

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K₀ H c D ε

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option maxHeartbeats 600000 in
private theorem exists_headCommonProduct (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    {A B : Seg} (hcomm : KPSegmentHeadsCommute hn hA K₀ H c D ε A B)
    {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree}
    (hLA : IsKPSegmentHead hn hA K₀ H c D ε A.val ωA LA)
    (hLB : IsKPSegmentHead hn hA K₀ H c D ε B.val ωB LB) :
    ∃ (ω : Char (A.val.degree + B.val.degree)) (P : 𝓡 (A.val.degree + B.val.degree)),
      IsKPCommutingProduct hn hA K₀ H c D ε A.val.degree_pos B.val.degree_pos rfl
        (Nat.add_comm _ _) LA LB ω P := by
  have hLAi := hLA.isIrreducible
  have hLBi := hLB.isIrreducible
  have hApos := A.val.degree_pos
  have hBpos := B.val.degree_pos
  have hex := hcalc.exists_character_pair (x := LA) (y := LB) hApos hBpos rfl hLAi hLBi
  obtain ⟨ω, P, hP⟩ := hex
  have hC : IsKPCommutingProduct hn hA K₀ H c D ε A.val.degree_pos B.val.degree_pos rfl
      (Nat.add_comm _ _) LA LB ω P :=
    hcomm ωA ωB LA LB hLA hLB rfl ω P hP
  exact ⟨ω, P, hC⟩

omit [NeZero n] in
/-- Weakly contained pairs with at least two inner members commute given
commutation of all smaller weakly contained pairs. -/
def KPHeadCommonSplitCommuteFor : Prop :=
  ∀ {m : ℕ}, KPNestedHeadCommuteBelow hn hA K₀ H c D ε m →
    ∀ A B : Seg, A.val.length + B.val.length = m → B.val.rank = A.val.rank →
      B.IsWeaklyContainedIn A → 1 < B.val.length →
      KPSegmentHeadsCommute hn hA K₀ H c D ε A B

include hH hψ in
set_option maxHeartbeats 2200000 in
/-- Split both nested intervals immediately after the first member of the
inner interval. The two products of corresponding pieces have disjoint
weak supports, so the double-split criterion gives commutation. -/
theorem kpHeadCommonSplitCommuteFor
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε) :
    KPHeadCommonSplitCommuteFor H hn hA c hc ψ D ε := by
  intro m ih A B hm hrank hcontain hBlen
  obtain ⟨k, hk, hstart, hend⟩ := hcontain
  let q := Int.toNat (B.val.start + k - A.val.start) + 1
  have hcut : A.val.start + (q : ℤ) = B.val.start + k + 1 := by
    dsimp only [q]
    omega
  have hq : 0 < q := Nat.succ_pos _
  have hqm : q < A.val.length := by omega
  let AI := A.initial q hq
  let AT := A.terminal q hqm
  let BI := B.initial 1 Nat.one_pos
  let BT := B.terminal 1 hBlen
  have hAIs : AI.val.start = A.val.start := rfl
  have hATs : AT.val.start = A.val.start + (q : ℤ) := rfl
  have hAIl : AI.val.length = q := rfl
  have hATl : AT.val.length = A.val.length - q := rfl
  have hBIs : BI.val.start = B.val.start := rfl
  have hBTs : BT.val.start = B.val.start + 1 := rfl
  have hBIl : BI.val.length = 1 := rfl
  have hBTl : BT.val.length = B.val.length - 1 := rfl
  have hInitial : KPSegmentHeadsCommute hn hA K₀ H c D ε AI BI :=
    ih AI BI (by omega) hrank ⟨k, hk, by omega, by omega⟩
  have hTerminal : KPSegmentHeadsCommute hn hA K₀ H c D ε AT BT :=
    ih AT BT (by omega) hrank ⟨k, hk, by omega, by omega⟩
  have hOuterInitial : KPSegmentHeadsCommute hn hA K₀ H c D ε A BI :=
    ih A BI (by omega) hrank ⟨k, hk, by omega, by omega⟩
  have hOuterTerminal : KPSegmentHeadsCommute hn hA K₀ H c D ε A BT :=
    ih A BT (by omega) hrank ⟨k, hk, by omega, by omega⟩
  intro ωA ωB LA LB hLA hLB N hAB ω P hP
  obtain ⟨ωAI, _, LAI, _, hLAI⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead AI
  obtain ⟨ωAT, _, LAT, _, hLAT⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead AT
  obtain ⟨ωBI, _, LBI, _, hLBI⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead BI
  obtain ⟨ωBT, _, LBT, _, hLBT⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead BT
  have hrev : KPSegmentHeadReversedSocleFor hn hA K₀ H c D ε :=
    kpSegmentHeadReversedSocleFor hζ H hH hn hA c hc ψ hψ D ε
  have hASplit := hcalc.segmentHead_split_subrepresentation_and_reverseQuotient A.val
    A.property.1.1 A.property.1.2 q hq hqm hLA hLAI hLAT
    (hrev A ωA LA hLA) (hrev AI ωAI LAI hLAI) (hrev AT ωAT LAT hLAT)
  have hBSplit := hcalc.segmentHead_split_subrepresentation_and_reverseQuotient B.val
    B.property.1.1 B.property.1.2 1 Nat.one_pos hBlen hLB hLBI hLBT
    (hrev B ωB LB hLB) (hrev BI ωBI LBI hLBI) (hrev BT ωBT LBT hLBT)
  obtain ⟨PA, QA, hPA, hQA, hLA_sub, hLA_quot⟩ := hASplit
  obtain ⟨PB, QB, hPB, hQB, hLB_sub, hLB_quot⟩ := hBSplit
  obtain ⟨_, XI, hXI⟩ := exists_headCommonProduct H hn hA c hc ψ D ε hcalc hInitial hLAI hLBI
  obtain ⟨_, XT, hXT⟩ := exists_headCommonProduct H hn hA c hc ψ D ε hcalc hTerminal hLAT hLBT
  obtain ⟨_, YI, hYI⟩ := exists_headCommonProduct H hn hA c hc ψ D ε hcalc hOuterInitial hLA hLBI
  obtain ⟨_, YT, hYT⟩ := exists_headCommonProduct H hn hA c hc ψ D ε hcalc hOuterTerminal hLA hLBT
  have hSuppI := KPProductCalculus.headPair_supportInMembers hζ H hH hn hA c hc ψ hψ D ε
    hcalc hfac hLAI hLBI hXI.2.1 hXI.1
  have hSuppT := KPProductCalculus.headPair_supportInMembers hζ H hH hn hA c hc ψ hψ D ε
    hcalc hfac hLAT hLBT hXT.2.1 hXT.1
  have hDisjoint : KPDisjointWeakCuspidalSupports (hn := hn) (hA := hA)
      (K := K₀) (H := H) (c := c) (D := D) (ε := ε) XT XI := by
    intro S T hS hT v hvS hvT
    have hRight : ∃ x : ℤ, A.val.start + q ≤ x ∧ A.weakClassAt x = v := by
      rcases hSuppT S hS v hvS with ⟨i, hi⟩ | ⟨j, hj⟩
      · refine ⟨AT.val.start + i.val, by omega, ?_⟩
        exact (AT.memberWeakClass_eq_weakClassAt i).symm.trans hi
      · refine ⟨BT.val.start + j.val + k, by omega, ?_⟩
        exact (hk _).symm.trans ((BT.memberWeakClass_eq_weakClassAt j).symm.trans hj)
    have hLeft : ∃ x : ℤ, x < A.val.start + q ∧ A.weakClassAt x = v := by
      rcases hSuppI T hT v hvT with ⟨i, hi⟩ | ⟨j, hj⟩
      · have hiBound : i.val < AI.val.length := i.isLt
        refine ⟨AI.val.start + i.val, by omega, ?_⟩
        exact (AI.memberWeakClass_eq_weakClassAt i).symm.trans hi
      · have hjBound : j.val < BI.val.length := j.isLt
        refine ⟨BI.val.start + j.val + k, by omega, ?_⟩
        exact (hk _).symm.trans ((BI.memberWeakClass_eq_weakClassAt j).symm.trans hj)
    obtain ⟨x, hx, hxv⟩ := hRight
    obtain ⟨y, hy, hyv⟩ := hLeft
    have he := A.weakClassAt_injective (hxv.trans hyv.symm)
    omega
  have hAIAT : AI.val.degree + AT.val.degree = A.val.degree :=
    A.val.initial_degree_add_terminal_degree q hq hqm
  have hBIBT : BI.val.degree + BT.val.degree = B.val.degree :=
    B.val.initial_degree_add_terminal_degree 1 Nat.one_pos hBlen
  have hATPos := AT.val.degree_pos
  have hBTPos := BT.val.degree_pos
  have hAIPos := AI.val.degree_pos
  have hBIPos := BI.val.degree_pos
  have hXTPos := Nat.add_pos_left hATPos BT.val.degree
  have hXIPos := Nat.add_pos_left hAIPos BI.val.degree
  have hSize : (AT.val.degree + BT.val.degree) + (AI.val.degree + BI.val.degree) = N := by omega
  let C := BlockShape.ofPair _ _ hXTPos hXIPos hSize
  let π := blockPairFamily (T := fun r => 𝓡 r) hXTPos hXIPos hSize XT XI
  have hπ := blockPairFamily_isIrreducible (K := K₀) (H := H) (c := c) (D := D) (ε := ε)
    hXTPos hXIPos hSize XT XI hXT.1 hXI.1
  have hBlocks : KPWeakCuspidalSupportsDisjoint (hn := hn) (hA := hA)
      (K := K₀) (H := H) (c := c) (D := D) (ε := ε) C π := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hDisjoint
    · exact hDisjoint.symm
    · exact (hij rfl).elim
  have hMult : IsKPProductJacquetMultiplicityOne hn hA K₀ H c D ε C Nat.zero_lt_two π ω :=
    fun m τ hτ => (hcrit.multiplicityOne_of_disjoint Nat.zero_lt_two hπ hBlocks m ω τ hτ).1
  have hPi := hcalc.isIrreducible_of_doublePeel hATPos hAIPos hBTPos hBIPos
    A.val.degree_pos B.val.degree_pos ((Nat.add_comm _ _).trans hAIAT) hAIAT
    ((Nat.add_comm _ _).trans hBIBT) hBIBT hAB rfl (Nat.add_comm _ _) rfl (Nat.add_comm _ _)
    rfl (Nat.add_comm _ _) rfl (Nat.add_comm _ _) hSize (by omega)
    hLAT.isIrreducible hLAI.isIrreducible hLA.isIrreducible
    hLBT.isIrreducible hLBI.isIrreducible hLB.isIrreducible
    hPA hLA_sub hQA hLA_quot hPB hLB_sub hQB hLB_quot hYT hYI hXT hXI hMult hP
  have hBA : B.val.degree + A.val.degree = N := (Nat.add_comm _ _).trans hAB
  obtain ⟨Q, hQ⟩ := hcalc.exists_pair_swap A.val.degree_pos B.val.degree_pos hAB hBA
    hLA.isIrreducible hLB.isIrreducible hP
  have hiso := (kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε).pair
    A.val.degree_pos B.val.degree_pos hAB hBA hLA.isIrreducible hLB.isIrreducible hP hQ hPi
  exact IsKPCommutingProduct.of_iso hP hQ hPi hiso.some

end Langlands.KazhdanPatterson
