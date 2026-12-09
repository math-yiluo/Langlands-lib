import Langlands.Covering.KazhdanPatterson.KPProductHeadOfDisjointSupport
import Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocleOverlap
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitReverseQuotient
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductWeakSupport
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadSplitReassociation

/-! # The irreducible head of a product of overlapping segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection
    ((K r).pointwiseMul (KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

namespace KPCuspidalSegment.OverlapPresentation

variable {A B : Seg} (Q : OverlapPresentation A B)

/-- The piece of the first interval strictly before the second interval. -/
abbrev leftPrefix : Seg := Q.whole.initial Q.offset Q.offset_pos

set_option maxHeartbeats 600000 in
/-- The terminal piece of the first segment starting at the second segment is
the intersection interval. -/
theorem left_terminal_support :
    (Q.left.terminal Q.offset Q.offset_lt_cut).val.support = Q.overlap.val.support := by
  let a := Q.whole.val.start + (Q.offset : ℤ)
  let l := Q.cut - Q.offset
  have hl : 0 < l := Nat.sub_pos_of_lt Q.offset_lt_cut
  exact (Q.whole.interval_support_eq_image_Ico a l hl).trans
    (Q.whole.interval_support_eq_image_Ico a l hl).symm

omit [NeZero n] in
/-- The intersection is contained in the second interval on the common line. -/
theorem overlap_isWeaklyContainedIn_right : Q.overlap.IsWeaklyContainedIn Q.right := by
  have hlen := Q.right_cut_lt_length
  refine ⟨0, fun y => by rw [add_zero]; rfl, ?_, ?_⟩
  · change Q.whole.val.start + (Q.offset : ℤ) ≤ Q.whole.val.start + (Q.offset : ℤ) + 0
    omega
  · change Q.whole.val.start + (Q.offset : ℤ) + 0 + ((Q.cut - Q.offset : ℕ) : ℤ) ≤
      Q.whole.val.start + (Q.offset : ℤ) + (Q.right.val.length : ℤ)
    omega

/-- The initial piece before the second segment and the intersection have
disjoint weak supports. -/
theorem leftPrefix_weakSupportsDisjoint_overlap : Q.leftPrefix.WeakSupportsDisjoint Q.overlap := by
  intro i j
  have hi : i.val < Q.offset := i.isLt
  refine KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne
    (Δ := Q.leftPrefix) (Δ' := Q.overlap) (i := i.val) (j := j.val) rfl rfl rfl ?_
  change Q.whole.val.start + (i.val : ℤ) ≠
    Q.whole.val.start + (Q.offset : ℤ) + (j.val : ℤ)
  omega

/-- The initial piece before the second segment and the second segment have
disjoint weak supports. -/
theorem leftPrefix_weakSupportsDisjoint_right : Q.leftPrefix.WeakSupportsDisjoint Q.right := by
  intro i j
  have hi : i.val < Q.offset := i.isLt
  refine KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne
    (Δ := Q.leftPrefix) (Δ' := Q.right) (i := i.val) (j := j.val) rfl rfl rfl ?_
  change Q.whole.val.start + (i.val : ℤ) ≠
    Q.whole.val.start + (Q.offset : ℤ) + (j.val : ℤ)
  omega

end KPCuspidalSegment.OverlapPresentation

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Pair" => IsKPPairProduct (hn := hn) (hA := hA)
  (K := K) (H := H) (c := c) (D := D) (ε := ε)

omit [NeZero n] in
private theorem segmentHead_irreducible
    {Δ : KPSegment.{u, u, u} (fun r => 𝒢 r) D ε} {ω : Char Δ.degree} {L : 𝓡 Δ.degree}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L) :
    letI := (D Δ.degree).topology; L.obj.IsIrreducible :=
  hL.choose_spec.choose_spec.2.1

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

set_option hygiene false in
local notation "Pair" => IsKPPairProduct (hn := hn) (hA := hA)
  (K := K₀) (H := H) (c := c) (D := D) (ε := ε)

include hH hψ in
set_option maxHeartbeats 1000000 in
private theorem headPair_weakSupportsDisjoint
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    {S J V : Seg} (hSJ : S.WeakSupportsDisjoint J) (hSV : S.WeakSupportsDisjoint V)
    {ωS : Char S.val.degree} {ωJ : Char J.val.degree} {ωV : Char V.val.degree}
    {LS : 𝓡 S.val.degree} {LJ : 𝓡 J.val.degree} {LV : 𝓡 V.val.degree}
    (hLS : IsKPSegmentHead hn hA K₀ H c D ε S.val ωS LS)
    (hLJ : IsKPSegmentHead hn hA K₀ H c D ε J.val ωJ LJ)
    (hLV : IsKPSegmentHead hn hA K₀ H c D ε V.val ωV LV)
    {ωC : Char (J.val.degree + V.val.degree)} {C : 𝓡 (J.val.degree + V.val.degree)}
    (hC : Pair J.val.degree_pos V.val.degree_pos rfl LJ LV ωC C)
    (hCi : letI := (D (J.val.degree + V.val.degree)).topology; C.obj.IsIrreducible) :
    KPDisjointWeakCuspidalSupports (hn := hn) (hA := hA)
      (K := K₀) (H := H) (c := c) (D := D) (ε := ε) C LS := by
  intro T R hT hR v hvT hvR
  let B := BlockShape.ofPair _ _ J.val.degree_pos V.val.degree_pos rfl
  let π := blockPairFamily (T := fun r => 𝓡 r) J.val.degree_pos V.val.degree_pos rfl LJ LV
  let support : Fin B.length → Multiset (KPWeakClass hn K₀ H c D ε) :=
    Fin.cons J.weakSupportMultiset (Fin.cons V.weakSupportMultiset finZeroElim)
  have hπ := blockPairFamily_isIrreducible (K := K₀) (H := H) (c := c) (D := D) (ε := ε)
    J.val.degree_pos V.val.degree_pos rfl LJ LV (segmentHead_irreducible hLJ)
    (segmentHead_irreducible hLV)
  have hs : ∀ i, IsKPWeakCuspidalSupport hn hA K₀ H c D ε (π i) (support i) := by
    intro i
    fin_cases i
    · exact hLJ.has_weakCuspidalSupport hζ H hH hn hA c hc ψ hψ D ε hfac J
    · exact hLV.has_weakCuspidalSupport hζ H hH hn hA c hc ψ hψ D ε hfac V
  have hsT := hC.weakCuspidalSupport_eq_sum_of_subrepresentation hcalc
    (Nat.add_pos_left J.val.degree_pos _) hπ hs hCi (SmoothRep.isSubrepresentation_self _) hT
  have hv : v ∈ J.weakSupportMultiset + V.weakSupportMultiset :=
    ((hsT.trans (Fin.sum_univ_two support)) ▸ hvT)
  have hsR : R = S.weakSupportMultiset :=
    hLS.isKPWeakCuspidalSupport_eq hζ H hH hn hA c hc ψ hψ D ε hfac S hR
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp (hsR ▸ hvR)
  rcases Multiset.mem_add.mp hv with hJ | hV
  · obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hJ
    exact hSJ i j (hi.trans hj.symm)
  · obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hV
    exact hSV i j (hi.trans hj.symm)

include hH hψ in
set_option maxHeartbeats 1500000 in
/-- In a common interval presentation, the head of the ordered product is
the product of the intersection and union cosocles. -/
theorem KPProductCalculus.isIrreducibleHead_overlapPresentation
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (hnested : KPNestedSegmentHeadsCommuteFor hn hA K₀ H c D ε)
    {A B : Seg} (Q : KPCuspidalSegment.OverlapPresentation A B)
    {N : ℕ} (hPdeg : Q.left.val.degree + Q.right.val.degree = N)
    (hWdeg : Q.overlap.val.degree + Q.whole.val.degree = N)
    {ω₁ : Char Q.left.val.degree} {ω₂ : Char Q.right.val.degree}
    {ωJ : Char Q.overlap.val.degree} {ωU : Char Q.whole.val.degree}
    {L₁ : 𝓡 Q.left.val.degree} {L₂ : 𝓡 Q.right.val.degree}
    {LJ : 𝓡 Q.overlap.val.degree} {LU : 𝓡 Q.whole.val.degree}
    (hL₁ : IsKPSegmentHead hn hA K₀ H c D ε Q.left.val ω₁ L₁)
    (hL₂ : IsKPSegmentHead hn hA K₀ H c D ε Q.right.val ω₂ L₂)
    (hLJ : IsKPSegmentHead hn hA K₀ H c D ε Q.overlap.val ωJ LJ)
    (hLU : IsKPSegmentHead hn hA K₀ H c D ε Q.whole.val ωU LU)
    {ω : Char N} {P W : 𝓡 N}
    (hP : Pair Q.left.val.degree_pos Q.right.val.degree_pos hPdeg L₁ L₂ ω P)
    (hW : Pair Q.overlap.val.degree_pos Q.whole.val.degree_pos hWdeg LJ LU ω W) :
    letI := (D N).topology
    Classification.IsIrreducibleHead P.obj.representation W.obj.representation := by
  have hq := Q.offset_pos
  have hqL : Q.offset < Q.left.val.length := Q.offset_lt_cut
  have hqU : Q.offset < Q.whole.val.length := Q.offset_lt_cut.trans Q.cut_lt_length
  have hSJ : Q.leftPrefix.val.degree + Q.overlap.val.degree = Q.left.val.degree :=
    Q.left.val.initial_degree_add_terminal_degree Q.offset hq hqL
  have hVS : Q.right.val.degree + Q.leftPrefix.val.degree = Q.whole.val.degree :=
    (Nat.add_comm _ _).trans (Q.whole.val.initial_degree_add_terminal_degree Q.offset hq hqU)
  obtain ⟨ωS, _, LS, _, hLS⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead Q.leftPrefix
  have hrev : KPSegmentHeadReversedSocleFor hn hA K₀ H c D ε :=
    kpSegmentHeadReversedSocleFor hζ H hH hn hA c hc ψ hψ D ε
  have hLsplit := hcalc.segmentHead_split_subrepresentation_and_reverseQuotient Q.left.val
    Q.left.property.1.1 Q.left.property.1.2 Q.offset hq hqL hL₁ hLS hLJ
    (hrev Q.left ω₁ L₁ hL₁) (hrev Q.leftPrefix ωS LS hLS) (hrev Q.overlap ωJ LJ hLJ)
  have hUsplit := hcalc.segmentHead_split_subrepresentation_and_reverseQuotient Q.whole.val
    Q.whole.property.1.1 Q.whole.property.1.2 Q.offset hq hqU hLU hLS hL₂
    (hrev Q.whole ωU LU hLU) (hrev Q.leftPrefix ωS LS hLS) (hrev Q.right ω₂ L₂ hL₂)
  have hSi := segmentHead_irreducible hLS
  have hJi := segmentHead_irreducible hLJ
  have hVi := segmentHead_irreducible hL₂
  have hJpos := Q.overlap.val.degree_pos
  have hVpos := Q.right.val.degree_pos
  have hex := hcalc.exists_character_pair (x := LJ) (y := L₂) hJpos hVpos rfl hJi hVi
  obtain ⟨ωC, C, hC⟩ := hex
  have hJV : KPSegmentHeadsCommute hn hA K₀ H c D ε Q.overlap Q.right :=
    hnested Q.right Q.overlap rfl Q.overlap_isWeaklyContainedIn_right
  have hJU : KPSegmentHeadsCommute hn hA K₀ H c D ε Q.overlap Q.whole :=
    hnested Q.whole Q.overlap rfl Q.overlap_isWeaklyContainedIn_whole
  have hM : IsKPCommutingProduct hn hA K₀ H c D ε hJpos hVpos rfl
      (Nat.add_comm _ _) LJ L₂ ωC C :=
    hJV ωJ ω₂ LJ L₂ hLJ hL₂ rfl ωC C hC
  have hWc : IsKPCommutingProduct hn hA K₀ H c D ε hJpos Q.whole.val.degree_pos
      hWdeg ((Nat.add_comm _ _).trans hWdeg) LJ LU ω W :=
    hJU ωJ ωU LJ LU hLJ hLU hWdeg ω W hW
  have hDisjoint := headPair_weakSupportsDisjoint hζ H hH hn hA c hc ψ hψ D ε hcalc hfac
    Q.leftPrefix_weakSupportsDisjoint_overlap Q.leftPrefix_weakSupportsDisjoint_right hLS hLJ hL₂
    hC hM.1
  have hTransfer : KPSplitPairHeadFor hn hA K₀ H c D ε := hcalc.isIrreducibleHead_of_splits
  refine hTransfer (X := LS) (Y := LJ) (Z := L₂) (L := L₁) (U := LU) (M := C) (P := P) (W := W)
    Q.leftPrefix.val.degree_pos hJpos hVpos hSJ hVS rfl hPdeg hWdeg hSi hJi hVi
    (segmentHead_irreducible hL₁) (segmentHead_irreducible hLU) hLsplit hUsplit hM hWc hP ?_
  intro R R' hR' hR hWR
  have hHead : KPDisjointPairProductHeadFor H hn hA c hc ψ D ε :=
    kpDisjointPairProductHeadFor hζ H hH hn hA c hc ψ hψ D ε hcrit
  exact hHead hR hR' hM.1 hSi hDisjoint hWc.1 hWR

omit [NeZero n] in
/-- In the overlapping case of Proposition 7.4 for `L`, the ordered product
has irreducible head the product of the intersection and union cosocles at
the same outer central character. -/
def KPOverlappingSegmentHeadFor : Prop :=
  ∀ {Δ₁ Δ₂ δ₁ J U : Seg},
    Δ₁.IsWeaklyEquivalent δ₁ → δ₁.Precedes Δ₂ →
    J.val.support = δ₁.val.support ∩ Δ₂.val.support →
    U.val.support = δ₁.val.support ∪ Δ₂.val.support →
    ∀ {ω₁ : Char Δ₁.val.degree} {ω₂ : Char Δ₂.val.degree}
      {ωJ : Char J.val.degree} {ωU : Char U.val.degree}
      {L₁ : 𝓡 Δ₁.val.degree} {L₂ : 𝓡 Δ₂.val.degree}
      {LJ : 𝓡 J.val.degree} {LU : 𝓡 U.val.degree},
      IsKPSegmentHead hn hA K₀ H c D ε Δ₁.val ω₁ L₁ →
      IsKPSegmentHead hn hA K₀ H c D ε Δ₂.val ω₂ L₂ →
      IsKPSegmentHead hn hA K₀ H c D ε J.val ωJ LJ →
      IsKPSegmentHead hn hA K₀ H c D ε U.val ωU LU →
      ∀ {N : ℕ} (hPdeg : Δ₁.val.degree + Δ₂.val.degree = N) {ω : Char N} {P : 𝓡 N},
        Pair Δ₁.val.degree_pos Δ₂.val.degree_pos hPdeg L₁ L₂ ω P →
        ∃ hWdeg : J.val.degree + U.val.degree = N,
          ∀ W : 𝓡 N, Pair J.val.degree_pos U.val.degree_pos hWdeg LJ LU ω W →
            letI := (D N).topology
            Classification.IsIrreducibleHead P.obj.representation W.obj.representation

include hH hψ in
set_option maxHeartbeats 1500000 in
/-- Transport the four factors to a common interval presentation and apply the
cosocle formula there at the given outer character. -/
theorem kpOverlappingSegmentHeadFor
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K₀ H c D ε)
    (hnested : KPNestedSegmentHeadsCommuteFor hn hA K₀ H c D ε) :
    KPOverlappingSegmentHeadFor H hn hA c hc ψ D ε := by
  intro Δ₁ Δ₂ δ₁ J U hw hpre hJ hU ω₁ ω₂ ωJ ωU L₁ L₂ LJ LU hL₁ hL₂ hLJ hLU N hPdeg ω P hP
  have hWdeg : J.val.degree + U.val.degree = N :=
    (KPCuspidalSegment.degree_inter_add_degree_union hw hU hJ).trans hPdeg
  refine ⟨hWdeg, ?_⟩
  intro W hW
  have hne : δ₁.val.support ∩ Δ₂.val.support ≠ ∅ := by
    intro h
    have hlen := congrArg Set.ncard (hJ.trans h)
    rw [KPCuspidalSegment.support_ncard, Set.ncard_empty] at hlen
    exact J.val.length_pos.ne' hlen
  obtain ⟨Q⟩ := hpre.nonempty_overlapPresentation hne
  have w₁ : Δ₁.IsWeaklyEquivalent Q.left := hw.of_support_eq_right Q.left_support.symm
  have w₂ : Δ₂.IsWeaklyEquivalent Q.right :=
    KPCuspidalSegment.isWeaklyEquivalent_of_support_eq Q.right_support.symm
  have wJ : J.IsWeaklyEquivalent Q.overlap :=
    KPCuspidalSegment.isWeaklyEquivalent_of_support_eq (hJ.trans Q.intersection_support.symm)
  have wU : U.IsWeaklyEquivalent Q.whole :=
    KPCuspidalSegment.isWeaklyEquivalent_of_support_eq (hU.trans Q.union_support.symm)
  have hLI := (w₁.constituents hUnique ω₁ L₁).2 hL₁
  have hLV := (w₂.constituents hUnique ω₂ L₂).2 hL₂
  have hLX := (wJ.constituents hUnique ωJ LJ).2 hLJ
  have hLY := (wU.constituents hUnique ωU LU).2 hLU
  have hPdeg' := (congrArg₂ Nat.add w₁.degree_eq w₂.degree_eq).symm.trans hPdeg
  have hWdeg' := (congrArg₂ Nat.add wJ.degree_eq wU.degree_eq).symm.trans hWdeg
  have hP' := IsKPInducedProduct.pair_transport Q.left.val.degree_pos Q.right.val.degree_pos
    hPdeg' w₁.degree_eq w₂.degree_eq (rfl : N = N) rfl hP
  have hW' := IsKPInducedProduct.pair_transport Q.overlap.val.degree_pos Q.whole.val.degree_pos
    hWdeg' wJ.degree_eq wU.degree_eq (rfl : N = N) rfl hW
  exact hcalc.isIrreducibleHead_overlapPresentation hζ H hH hn hA c hc ψ hψ D ε
    hcrit hfac hnested Q hPdeg' hWdeg' hLI hLV hLX hLY hP' hW'

end Family

end Langlands.KazhdanPatterson
