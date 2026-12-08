import Langlands.Covering.KazhdanPatterson.KPBlockInductionSocle
import Langlands.Covering.KazhdanPatterson.KPProductSocleTransfer
import Langlands.Covering.KazhdanPatterson.KPSegmentTriplePeel
import Langlands.Covering.KazhdanPatterson.KPSegmentUnlinkedCases

/-! # The irreducible socle of the reverse product of preceding segment socles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open _root_.CategoryTheory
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
/-- A weak class occurs in every Jacquet head of the second factor and in no weak cuspidal
support of the first factor. -/
def KPPairJacquetHeadAvoidance {a b : ℕ} (X : 𝓡 a) (Y : 𝓡 b) : Prop :=
  ∃ v : KPWeakClass hn K H c D ε,
    KPAvoidsWeakClass hn hA K H c D ε X v ∧ KPJacquetHeadContains hn hA K H c D ε Y v

omit [NeZero n] in
set_option maxHeartbeats 800000 in
/-- If the second factor has a fixed head class missing from the first factor, every support
matrix of the two factors is diagonal. -/
theorem IsKPSupportMatrix.eq_zero_of_pairJacquetHeadAvoidance
    {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) {X : 𝓡 a} {Y : 𝓡 b}
    {P : Fin 2 → Fin 2 → Multiset (KPWeakClass hn K H c D ε)}
    (hP : IsKPSupportMatrix hn hA K H c D ε (BlockShape.ofPair a b ha hb h)
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h X Y) P)
    (havoid : KPPairJacquetHeadAvoidance hn hA K H c D ε X Y) :
    ∀ i j, i ≠ j → P i j = 0 := by
  obtain ⟨v, hX, hY⟩ := havoid
  have h10 : P 1 0 = 0 := by
    by_contra hne
    have hfilter : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by
      ext i
      simp
    have hz : (∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), P 1 j) ≠ 0 := by
      rw [hfilter, Finset.sum_singleton]
      exact hne
    have hv : v ∈ ∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), P 1 j :=
      hP.mem_head (1 : Fin 2) (0 : Fin 2) hY hz
    rw [hfilter, Finset.sum_singleton] at hv
    exact hX _ (hP.1 (0 : Fin 2)) (Multiset.mem_sum.2 ⟨(1 : Fin 2), Finset.mem_univ _, hv⟩)
  have h01 : P 0 1 = 0 := by
    by_contra hne
    let size : KPWeakClass hn K H c D ε → ℕ := fun x => x.1
    have hcol : ((∑ i : Fin 2, P i 0).map size).sum = a := (hP.1 (0 : Fin 2)).sum_fst_eq
    have hrow : ((∑ i : Fin 2, P 0 i).map size).sum = a := (hP.2.1 (0 : Fin 2)).sum_fst_eq
    rw [Fin.sum_univ_two, h10, add_zero] at hcol
    rw [Fin.sum_univ_two, Multiset.map_add, Multiset.sum_add] at hrow
    have hpos : 0 < ((P 0 1).map size).sum :=
      sum_fst_pos_of_ne_zero (fun x hx => (hP.2.1 (0 : Fin 2)).fst_pos x
        (Multiset.mem_sum.2 ⟨(1 : Fin 2), Finset.mem_univ _, hx⟩)) hne
    omega
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h10
  · exact (hij rfl).elim

omit [NeZero n] in
/-- The diagonal support matrices furnished by head avoidance give Jacquet multiplicity one. -/
theorem KPJacquetInductionSupportCriterionFor.pairMultiplicityOne_of_headAvoidance
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) {X : 𝓡 a} {Y : 𝓡 b}
    (hXi : letI := (D a).topology; X.obj.IsIrreducible)
    (hYi : letI := (D b).topology; Y.obj.IsIrreducible)
    (havoid : KPPairJacquetHeadAvoidance hn hA K H c D ε X Y)
    (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ) :
    IsKPProductJacquetMultiplicityOne hn hA K H c D ε (BlockShape.ofPair a b ha hb h)
      Nat.zero_lt_two (blockPairFamily (T := fun s => 𝓡 s) ha hb h X Y) ω :=
  fun m τ hτ => (hcrit N _ _ _ (blockPairFamily_isIrreducible ha hb h X Y hXi hYi) m ω τ hτ
    fun _ hP => hP.eq_zero_of_pairJacquetHeadAvoidance ha hb h havoid).1

omit [NeZero n] in
set_option maxHeartbeats 800000 in
/-- An induced product with Jacquet multiplicity one has an irreducible genuine socle. -/
theorem IsKPInducedProduct.exists_isIrreducibleSocle_of_jacquetMultiplicityOne
    {N : ℕ} {B : BlockShape N} {hB : 0 < B.length} {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε B hB π ω P) (hN : 0 < N)
    (hmult : IsKPProductJacquetMultiplicityOne hn hA K H c D ε B hB π ω) :
    letI := (D N).topology
    ∃ S : 𝓡 N, Classification.IsIrreducibleSocle P.obj.representation S.obj.representation := by
  let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
  let _ : Nontrivial P.obj := hP.nontrivial hN
  have hfin := hP.hasFiniteLength
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  let Q := (kpNormalizedInduction (𝒢 N) (D N) hn ε B).obj τ
  let E : Q.obj ≅ P.obj := (ObjectProperty.ι _).mapIso e
  have hnz : Nontrivial Q.obj := (SmoothRep.equivOfIso E.symm).injective.nontrivial
  obtain ⟨S, hS, _⟩ := kpInduced_exists_irreducibleSocle_of_jacquetMultiplicity_one
    (𝒢 N) (D N) hn ε B τ hτ.1 (Aubert.General.RepresentedParabolic.hasFiniteLength_of_iso E.symm hfin)
    hnz (hmult m τ hτ)
  exact ⟨S, hS.of_equiv (SmoothRep.equivOfIso E)⟩

set_option maxHeartbeats 800000 in
/-- Equal ranked supports give equal weak classes at the same offset on the two cuspidal
lines, assuming uniqueness of the reducibility exponent. -/
theorem KPCuspidalSegment.memberWeakClass_eq_of_support_eq
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) {A B : Seg}
    (h : A.val.support = B.val.support) (i : ℕ) : A.memberWeakClass i = B.memberWeakClass i := by
  have h0 : A.memberWeakClass 0 = B.memberWeakClass 0 :=
    congrArg Prod.snd (KPCuspidalSegment.weakLabel_eq_of_support_eq h)
  simp only [KPCuspidalSegment.memberWeakClass_eq_weakClassAt, Nat.cast_zero, add_zero] at h0
  simpa only [KPCuspidalSegment.memberWeakClass_eq_weakClassAt] using
    KPCuspidalSegment.weakClassAt_add_of_eq hUnique h0 (i : ℤ)

/-- The first weak class of a preceding segment is absent from the later segment. -/
theorem KPCuspidalSegment.Precedes.memberWeakClass_ne_first
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) {A B : Seg} (h : A.Precedes B)
    (i : ℕ) : B.memberWeakClass i ≠ A.memberWeakClass 0 := by
  obtain ⟨_, E, a₂, l₂, hl₂, hE, hR, hstart, _, _⟩ := h
  have hn := KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne
    (Δ := E.interval a₂ l₂ hl₂) (Δ' := E) (i := i) (j := 0) rfl rfl rfl (by
      change a₂ + (i : ℤ) ≠ E.val.start + (0 : ℤ)
      omega)
  intro he
  exact hn ((KPCuspidalSegment.memberWeakClass_eq_of_support_eq hUnique hR i).trans
    (he.trans (KPCuspidalSegment.memberWeakClass_eq_of_support_eq hUnique hE.symm 0)))

set_option maxHeartbeats 1000000 in
/-- If `A` precedes `B`, every product `Z(B) × Z(A)` has an irreducible genuine socle. -/
theorem IsKPPairProduct.exists_isIrreducibleSocle_of_reversed_precedes
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε) (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {A B : Seg} (hpre : A.Precedes B)
    {ωA : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ}
    {ωB : Subgroup.center (𝒢 B.val.degree).Extension →* ℂˣ}
    {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
    (hZB : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB)
    {N : ℕ} (h : B.val.degree + A.val.degree = N)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) B.val.degree_pos A.val.degree_pos h ZB ZA ω P) :
    letI := (D N).topology
    ∃ S : 𝓡 N, Classification.IsIrreducibleSocle P.obj.representation S.obj.representation := by
  let v := A.memberWeakClass 0
  have havoid : KPPairJacquetHeadAvoidance hn hA K H c D ε ZB ZA := by
    refine ⟨v, ?_, IsKPSegmentSocle.kpJacquetHeadContains hhead hfac A hZA⟩
    obtain ⟨S, hS, hmem⟩ := IsKPSegmentSocle.exists_unique_support hfac B hZB
    intro T hT hv
    rw [hS T hT] at hv
    obtain ⟨i, hi⟩ := hmem v hv
    exact hpre.memberWeakClass_ne_first hUnique i hi
  have hN := (Nat.add_pos_right B.val.degree A.val.degree_pos).trans_eq h
  exact IsKPInducedProduct.exists_isIrreducibleSocle_of_jacquetMultiplicityOne hP hN
    (hcrit.pairMultiplicityOne_of_headAvoidance B.val.degree_pos A.val.degree_pos h
      hZB.isIrreducible hZA.isIrreducible havoid ω)

end Langlands.KazhdanPatterson
