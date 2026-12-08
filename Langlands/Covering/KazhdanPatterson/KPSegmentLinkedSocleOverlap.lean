import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualOrdering
import Langlands.Covering.KazhdanPatterson.KPProductSocleTransfer
import Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocle
import Langlands.Covering.KazhdanPatterson.KPSegmentOverlapPresentation
import Langlands.Covering.KazhdanPatterson.KPSegmentTriplePeel
import Langlands.Covering.KazhdanPatterson.KPSegmentUnlinkedCases
import Langlands.Covering.KazhdanPatterson.KPTripleSupportDisjointLast

/-! # The irreducible socle formula for overlapping segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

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
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

variable (hn hA K H c D ε) in
/-- The products of segment socles commute and are irreducible for weakly nested segments
of the same rank. -/
def KPNestedSegmentsCommuteFor : Prop :=
  ∀ A B : Seg, B.val.rank = A.val.rank → B.IsWeaklyContainedIn A →
    KPSegmentsCommute hn hA K H c D ε A B

namespace KPCuspidalSegment.OverlapPresentation

variable {A B : Seg} (Q : OverlapPresentation A B)

omit [NeZero n] in
/-- The intersection is contained in the first interval on the common cuspidal line. -/
theorem overlap_isWeaklyContainedIn_left : Q.overlap.IsWeaklyContainedIn Q.left := by
  have hoffset := Q.offset_lt_cut
  refine ⟨0, fun y => by rw [add_zero]; rfl, ?_, ?_⟩
  · change Q.whole.val.start ≤ Q.whole.val.start + (Q.offset : ℤ) + 0
    omega
  · change Q.whole.val.start + (Q.offset : ℤ) + 0 + ((Q.cut - Q.offset : ℕ) : ℤ) ≤
      Q.whole.val.start + (Q.cut : ℤ)
    omega

omit [NeZero n] in
/-- The intersection is contained in the union interval on the common cuspidal line. -/
theorem overlap_isWeaklyContainedIn_whole : Q.overlap.IsWeaklyContainedIn Q.whole := by
  have hoffset := Q.offset_lt_cut
  have hcut := Q.cut_lt_length
  refine ⟨0, fun y => by rw [add_zero]; rfl, ?_, ?_⟩
  · change Q.whole.val.start ≤ Q.whole.val.start + (Q.offset : ℤ) + 0
    omega
  · change Q.whole.val.start + (Q.offset : ℤ) + 0 + ((Q.cut - Q.offset : ℕ) : ℤ) ≤
      Q.whole.val.start + (Q.whole.val.length : ℤ)
    omega

/-- No weak class of the intersection occurs in the terminal piece beyond the first interval. -/
theorem overlap_weakSupportsDisjoint_tail : Q.overlap.WeakSupportsDisjoint Q.tail := by
  intro i j
  have hi : i.val < Q.cut - Q.offset := i.isLt
  refine KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne
    (Δ := Q.overlap) (Δ' := Q.tail) (i := i.val) (j := j.val) rfl rfl rfl ?_
  change Q.whole.val.start + (Q.offset : ℤ) + (i.val : ℤ) ≠
    Q.whole.val.start + (Q.cut : ℤ) + (j.val : ℤ)
  omega

/-- The first weak class of the earlier segment is absent from the intersection. -/
theorem overlap_memberWeakClass_ne_left_zero (i : ℕ) :
    Q.overlap.memberWeakClass i ≠ Q.left.memberWeakClass 0 := by
  have hoffset := Q.offset_pos
  refine KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne
    (Δ := Q.overlap) (Δ' := Q.left) (i := i) (j := 0) rfl rfl rfl ?_
  change Q.whole.val.start + (Q.offset : ℤ) + (i : ℤ) ≠ Q.whole.val.start + 0
  omega

end KPCuspidalSegment.OverlapPresentation

omit [NeZero n] in
/-- Disjoint weak supports of two segments give disjoint weak cuspidal supports of their
segment socles. -/
theorem KPDisjointWeakCuspidalSupports.of_segmentSocles
    (hfac : KPTensorFactorsFor hn hA K H c D ε) {A B : Seg}
    (hAB : A.WeakSupportsDisjoint B)
    {ωA : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ}
    {ωB : Subgroup.center (𝒢 B.val.degree).Extension →* ℂˣ}
    {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
    (hZB : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB) :
    KPDisjointWeakCuspidalSupports (hn := hn) (hA := hA) ZA ZB := by
  obtain ⟨SA, hSA, hSA'⟩ := hZA.exists_unique_support hfac A
  obtain ⟨SB, hSB, hSB'⟩ := hZB.exists_unique_support hfac B
  intro S T hS hT v hvS hvT
  obtain ⟨i, hi⟩ := hSA' v ((hSA S hS) ▸ hvS)
  obtain ⟨j, hj⟩ := hSB' v ((hSB T hT) ▸ hvT)
  exact hAB i j (hi.trans hj.symm)

private theorem ndrec_roundTrip {M : ℕ → Sort*} {a b : ℕ} (e : a = b) (x : M a) :
    Eq.ndrec (motive := M) (Eq.ndrec (motive := M) x e) e.symm = x := by
  cases e
  rfl

set_option maxHeartbeats 1500000 in
/-- On a common interval presentation in precedence order, the product of the intersection and
union segment socles is the irreducible socle of the product of the original segment socles. -/
theorem KPProductCalculus.isIrreducibleSocle_overlapPresentation
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hnested : KPNestedSegmentsCommuteFor hn hA K H c D ε)
    {A B : Seg} (Q : KPCuspidalSegment.OverlapPresentation A B)
    {N : ℕ} (hPdeg : Q.left.val.degree + Q.right.val.degree = N)
    (hWdeg : Q.overlap.val.degree + Q.whole.val.degree = N)
    {ω₁ : Subgroup.center (𝒢 Q.left.val.degree).Extension →* ℂˣ}
    {ω₂ : Subgroup.center (𝒢 Q.right.val.degree).Extension →* ℂˣ}
    {ωJ : Subgroup.center (𝒢 Q.overlap.val.degree).Extension →* ℂˣ}
    {ωU : Subgroup.center (𝒢 Q.whole.val.degree).Extension →* ℂˣ}
    {Z₁ : 𝓡 Q.left.val.degree} {Z₂ : 𝓡 Q.right.val.degree}
    {ZJ : 𝓡 Q.overlap.val.degree} {ZU : 𝓡 Q.whole.val.degree}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Q.left.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Q.right.val ω₂ Z₂)
    (hZJ : IsKPSegmentSocle hn hA K H c D ε Q.overlap.val ωJ ZJ)
    (hZU : IsKPSegmentSocle hn hA K H c D ε Q.whole.val ωU ZU)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P W : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA)
      Q.left.val.degree_pos Q.right.val.degree_pos hPdeg Z₁ Z₂ ω P)
    (hW : IsKPPairProduct (hn := hn) (hA := hA)
      Q.overlap.val.degree_pos Q.whole.val.degree_pos hWdeg ZJ ZU ω W) :
    letI := (D N).topology
    Classification.IsIrreducibleSocle P.obj.representation W.obj.representation := by
  let q := Q.cut - Q.offset
  have hq : 0 < q := Nat.sub_pos_of_lt Q.offset_lt_cut
  have hqm : q < Q.right.val.length := Q.right_cut_lt_length
  have hcut : 0 < Q.cut := Q.offset_pos.trans Q.offset_lt_cut
  have hJpos := Q.overlap.val.degree_pos
  have hLpos := Q.left.val.degree_pos
  have hRpos := Q.tail.val.degree_pos
  have wR : Q.tail.IsWeaklyEquivalent (Q.right.terminal q hqm) :=
    KPCuspidalSegment.isWeaklyEquivalent_of_support_eq Q.right_terminal_support.symm
  have hJR : Q.overlap.val.degree + Q.tail.val.degree = Q.right.val.degree :=
    (congrArg (Q.overlap.val.degree + ·) wR.degree_eq).trans
      (Q.right.val.initial_degree_add_terminal_degree q hq hqm)
  have hLR : Q.left.val.degree + Q.tail.val.degree = Q.whole.val.degree :=
    Q.whole.val.initial_degree_add_terminal_degree Q.cut hcut Q.cut_lt_length
  obtain ⟨ωR, ZR, hZR⟩ := hex Q.tail
  have hZR' := (wR.constituents hUnique ωR ZR).1 hZR
  obtain ⟨IV, hIV', hVIV⟩ := hcalc.exists_initialSplit_product Q.right.val
    Q.right.property.1.1 Q.right.property.1.2 q hq hqm hZ₂ hZJ hZR'
  have hIV : IsKPPairProduct (hn := hn) (hA := hA) hJpos hRpos hJR ZJ ZR ω₂ IV := by
    have ht := IsKPInducedProduct.pair_transport hJpos hRpos hJR rfl wR.degree_eq.symm rfl rfl hIV'
    exact ndrec_roundTrip (M := fun s => 𝓡 s) wR.degree_eq ZR ▸ ht
  obtain ⟨IU, hIU, hUIU⟩ := hcalc.exists_initialSplit_product Q.whole.val
    Q.whole.property.1.1 Q.whole.property.1.2 Q.cut hcut Q.cut_lt_length hZU hZ₁ hZR
  have hcommL := (hnested Q.left Q.overlap rfl Q.overlap_isWeaklyContainedIn_left).symm
  obtain ⟨ωC, C, hC⟩ := hcalc.exists_isKPCommutingProduct hcommL hZJ hZ₁ rfl (Nat.add_comm _ _)
  have hcommU := (hnested Q.whole Q.overlap rfl Q.overlap_isWeaklyContainedIn_whole).symm
  have hswap : Q.whole.val.degree + Q.overlap.val.degree = N :=
    (Nat.add_comm _ _).trans hWdeg
  obtain ⟨W', hW'⟩ := hcalc.exists_pair_swap hJpos Q.whole.val.degree_pos hWdeg hswap
    hZJ.isIrreducible hZU.isIrreducible hW
  have hWi := (hcommU ωJ ωU ZJ ZU hZJ hZU hWdeg hswap ω W W' hW hW').1
  have hdisL : Q.left.WeakSupportsDisjoint Q.tail := fun i _ =>
    Q.whole.initial_memberWeakClass_ne_terminal hcut Q.cut_lt_length i.isLt
  have hJR' := KPDisjointWeakCuspidalSupports.of_segmentSocles hfac
    Q.overlap_weakSupportsDisjoint_tail hZJ hZR
  have hLR' := KPDisjointWeakCuspidalSupports.of_segmentSocles hfac hdisL hZ₁ hZR
  obtain ⟨S, hS, hSm⟩ := hZJ.exists_unique_support hfac Q.overlap
  have havoids : KPAvoidsWeakClass hn hA K H c D ε ZJ (Q.left.memberWeakClass 0) := by
    intro T hT hm
    obtain ⟨i, hi⟩ := hSm _ ((hS T hT) ▸ hm)
    exact Q.overlap_memberWeakClass_ne_left_zero i hi
  have hcontains := hZ₁.kpJacquetHeadContains hhead hfac Q.left
  have htriple : Q.overlap.val.degree + Q.left.val.degree + Q.tail.val.degree = N := by
    omega
  have hmult := hcrit.tripleMultiplicityOne_of_disjoint_last hJpos hLpos hRpos htriple
    hZJ.isIrreducible hZ₁.isIrreducible hZR.isIrreducible hJR' hLR' hS havoids hcontains ω
  exact hcalc.isIrreducibleSocle_of_pairEmbeddings hJpos hLpos hRpos rfl hJR hLR hPdeg hWdeg
    hZJ.isIrreducible hZ₁.isIrreducible hZR.isIrreducible hZ₂.isIrreducible hZU.isIrreducible
    hC hIV hVIV hIU hUIU hP hW hWi hmult

set_option maxHeartbeats 1500000 in
/-- The nonempty-intersection socle formula in precedence order. A product of the intersection
and union segment socles at the same outer character is the irreducible socle. -/
theorem KPProductCalculus.isIrreducibleSocle_of_precedes_of_overlap
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hnested : KPNestedSegmentsCommuteFor hn hA K H c D ε)
    {Δ₁ Δ₂ δ₁ J U : Seg}
    (hw : Δ₁.IsWeaklyEquivalent δ₁) (hpre : δ₁.Precedes Δ₂)
    (hJ : J.val.support = δ₁.val.support ∩ Δ₂.val.support)
    (hU : U.val.support = δ₁.val.support ∪ Δ₂.val.support)
    {ω₁ : Subgroup.center (𝒢 Δ₁.val.degree).Extension →* ℂˣ}
    {ω₂ : Subgroup.center (𝒢 Δ₂.val.degree).Extension →* ℂˣ}
    {ωJ : Subgroup.center (𝒢 J.val.degree).Extension →* ℂˣ}
    {ωU : Subgroup.center (𝒢 U.val.degree).Extension →* ℂˣ}
    {Z₁ : 𝓡 Δ₁.val.degree} {Z₂ : 𝓡 Δ₂.val.degree} {ZJ : 𝓡 J.val.degree} {ZU : 𝓡 U.val.degree}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂)
    (hZJ : IsKPSegmentSocle hn hA K H c D ε J.val ωJ ZJ)
    (hZU : IsKPSegmentSocle hn hA K H c D ε U.val ωU ZU)
    {N : ℕ} (hPdeg : Δ₁.val.degree + Δ₂.val.degree = N) (hWdeg : J.val.degree + U.val.degree = N)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P W : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) Δ₁.val.degree_pos Δ₂.val.degree_pos hPdeg Z₁ Z₂ ω P)
    (hW : IsKPPairProduct (hn := hn) (hA := hA) J.val.degree_pos U.val.degree_pos hWdeg ZJ ZU ω W) :
    letI := (D N).topology
    Classification.IsIrreducibleSocle P.obj.representation W.obj.representation := by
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
  have hZI := (w₁.constituents hUnique ω₁ Z₁).1 hZ₁
  have hZV := (w₂.constituents hUnique ω₂ Z₂).1 hZ₂
  have hZX := (wJ.constituents hUnique ωJ ZJ).1 hZJ
  have hZY := (wU.constituents hUnique ωU ZU).1 hZU
  have hPdeg' := (congrArg₂ Nat.add w₁.degree_eq w₂.degree_eq).symm.trans hPdeg
  have hWdeg' := (congrArg₂ Nat.add wJ.degree_eq wU.degree_eq).symm.trans hWdeg
  have hP' := IsKPInducedProduct.pair_transport Q.left.val.degree_pos Q.right.val.degree_pos
    hPdeg' w₁.degree_eq w₂.degree_eq (rfl : N = N) rfl hP
  have hW' := IsKPInducedProduct.pair_transport Q.overlap.val.degree_pos Q.whole.val.degree_pos
    hWdeg' wJ.degree_eq wU.degree_eq (rfl : N = N) rfl hW
  exact hcalc.isIrreducibleSocle_overlapPresentation hcrit hfac hhead hex hUnique hnested Q
    hPdeg' hWdeg' hZI hZV hZX hZY hP' hW'

end Langlands.KazhdanPatterson
