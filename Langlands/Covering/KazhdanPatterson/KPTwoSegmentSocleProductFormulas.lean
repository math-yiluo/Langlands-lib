import Langlands.Covering.KazhdanPatterson.KPSegmentWeaklyLinkedLengthTwo
import Langlands.Covering.KazhdanPatterson.KPSegmentEqualCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentDifferentRankCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonBaseProof
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorJacquetLengthProof

/-! # The two-segment product formulas for segment socles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

omit [NeZero n] in
/-- The length, irreducibility and socle formulas for products of segment socles
at a prescribed compatible central character. -/
def KPTwoSegmentSocleProductFormulasFor : Prop :=
  ∀ (A B : Seg), let N := A.val.degree + B.val.degree
    ∀ {ωA : Char A.val.degree} {ωB : Char B.val.degree}
      {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree},
      IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA →
      IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB →
      ∀ {ω : Char N} {P : 𝓡 N},
        IsKPPairProduct (hn := hn) (hA := hA) A.val.degree_pos B.val.degree_pos rfl ZA ZB ω P →
        (A.IsWeaklyLinked B → (letI := (D N).topology; repLength P.obj.representation = 2)) ∧
        (¬ A.IsWeaklyLinked B → (letI := (D N).topology; P.obj.IsIrreducible)) ∧
        ∀ {E U : Seg}, A.IsWeaklyEquivalent E → E.Precedes B →
          U.val.support = E.val.support ∪ B.val.support →
          (∀ J : Seg, J.val.support = E.val.support ∩ B.val.support →
            ∃ h : J.val.degree + U.val.degree = N,
              ∀ {ωJ : Char J.val.degree} {ωU : Char U.val.degree}
                {ZJ : 𝓡 J.val.degree} {ZU : 𝓡 U.val.degree},
                IsKPSegmentSocle hn hA K H c D ε J.val ωJ ZJ →
                IsKPSegmentSocle hn hA K H c D ε U.val ωU ZU →
                ∀ W : 𝓡 N,
                  IsKPPairProduct (hn := hn) (hA := hA) J.val.degree_pos U.val.degree_pos h ZJ ZU ω W →
                  letI := (D N).topology
                  IsIrreducibleSocle P.obj.representation W.obj.representation) ∧
          (E.val.support ∩ B.val.support = ∅ →
            ∃ h : U.val.degree = N,
              ∀ ZU : 𝓡 U.val.degree,
                IsKPSegmentSocle hn hA K H c D ε U.val (Eq.ndrec (motive := fun s => Char s) ω h.symm) ZU →
                letI := (D N).topology
                IsIrreducibleSocle P.obj.representation (Eq.ndrec (motive := fun s => 𝓡 s) ZU h).obj.representation)

end Family

section HilbertFamily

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

local notation "K₀" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)

include hH hψ in
set_option maxHeartbeats 850000 in
private theorem kpReverseSegmentProductLengthTwoFor
    (hBase : KPSegmentSingletonBaseStatement.{u})
    (hTensor : KPMetaplecticTensorJacquetLengthStatement.{u}) :
    KPReverseSegmentProductLengthTwoFor hn hA K₀ H c D ε := by
  let calcFor := fun η => kpProductCalculus kpProductAssociativity kpOneBlockProduct
    F n hζ hn hA H hH c hc ψ hψ D η
  let crit := fun η => kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion
    F n hζ hn hA H hH c hc ψ hψ D η
  have fac (η : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPTensorFactorsFor hn hA K₀ H c D η :=
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D η
  let head := fun η => kpSegmentHeadSupportFor hζ H hH hn hA c hc ψ hψ D η
  let hex := fun η => kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D η
  have unique (η : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPReducibilityExponentUnique hn hA K₀ H c D η :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D η
  have nested (η : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPNestedSegmentsCommuteFor hn hA K₀ H c D η := by
    intro A B hr hcont
    exact kpNestedCommuteBelow hζ H hH hn hA c hc ψ hψ D hBase
      (kpSegmentsCommute_of_equal hζ H hH hn hA c hc ψ hψ D)
      (A.val.length + B.val.length + 1) η A B (Nat.lt_succ_self _) hr hcont
  have hdual : KPSegmentSocleContragredientFor hn hA K₀ H c D ε :=
    KPSegmentSocleContragredientFor.of_formulas
      (kpSegmentContragredientStatement F n hζ hn hA H hH c hc ψ hψ D ε)
  have hAt := kpSegmentSocleHead.constituentsAtScalarFor hζ H hH hn hA c hc ψ hψ D ε (calcFor ε)
  have hLength : KPMetaplecticTensorJacquetLengthFor hn hA K₀ H c D ε :=
    hTensor.for_family hζ hH hc ψ hψ D ε
  have hHead : KPReverseSegmentHeadUniformCountFor hn hA K₀ H c D ε :=
    (calcFor ε).reverseSegmentHeadUniformCountFor (calcFor ε.inverse) (crit ε.inverse)
      (fac ε.inverse) (head ε.inverse) (hex ε.inverse) (unique ε.inverse) (nested ε.inverse) hdual
      (hex ε) hAt hLength
  have hBound : ∀ m, KPReverseSegmentSocleUniformBoundAt hn hA K₀ H c D ε m :=
    (calcFor ε).reverseSegmentSocleUniformBoundAt (crit ε) (fac ε) (head ε) (unique ε)
      (hex ε) (kpSegmentsCommute_of_areSeparated hζ H hH hn hA c hc ψ hψ D ε) hLength
  intro A B hpre ωA ωB ZA ZB hZA hZB N h ω P hP
  exact (calcFor ε).reverseSegmentProductLengthTwoFor (crit ε) (fac ε) (head ε) (unique ε)
    hBound hHead hLength hpre hZA hZB h hP

include hH hψ in
set_option maxHeartbeats 1000000 in
/-- The \(Z\) formulas of Kaplan–Lapid–Zou, Proposition 7.4, given the singleton
base and the metaplectic tensor Jacquet length formula. -/
theorem kpTwoSegmentSocleProductFormulasFor
    (hBase : KPSegmentSingletonBaseStatement.{u})
    (hTensor : KPMetaplecticTensorJacquetLengthStatement.{u}) :
    KPTwoSegmentSocleProductFormulasFor hn hA K₀ H c D ε := by
  let hCalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ D ε
  have crit := kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion
    F n hζ hn hA H hH c hc ψ hψ D ε
  have fac : KPTensorFactorsFor hn hA K₀ H c D ε :=
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε
  have head := kpSegmentHeadSupportFor hζ H hH hn hA c hc ψ hψ D ε
  have hex := kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D ε
  have unique : KPReducibilityExponentUnique hn hA K₀ H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  have nested : KPNestedSegmentsCommuteFor hn hA K₀ H c D ε := by
    intro A B hr hcont
    exact kpNestedCommuteBelow hζ H hH hn hA c hc ψ hψ D hBase
      (kpSegmentsCommute_of_equal hζ H hH hn hA c hc ψ hψ D)
      (A.val.length + B.val.length + 1) ε A B (Nat.lt_succ_self _) hr hcont
  have hDual : KPSegmentSocleContragredientFor hn hA K₀ H c D ε :=
    KPSegmentSocleContragredientFor.of_formulas
      (kpSegmentContragredientStatement F n hζ hn hA H hH c hc ψ hψ D ε)
  have hRev : KPReverseSegmentProductLengthTwoFor hn hA K₀ H c D ε :=
    kpReverseSegmentProductLengthTwoFor hζ H hH hn hA c hc ψ hψ D ε hBase hTensor
  have hRev' : KPReverseSegmentProductLengthTwoFor hn hA K₀ H c D ε.inverse :=
    kpReverseSegmentProductLengthTwoFor hζ H hH hn hA c hc ψ hψ D ε.inverse hBase hTensor
  have hlen : KPWeaklyLinkedSocleProductLengthTwoFor hn hA K₀ H c D ε :=
    KPWeaklyLinkedSocleProductLengthTwoFor.of_reverse hRev hRev' hDual unique
  intro A B N ωA ωB ZA ZB hZA hZB ω P hP
  refine ⟨fun hlink => hlen hlink hZA hZB rfl hP, ?_, ?_⟩
  · intro hnlink
    have hcomm : KPSegmentsCommute hn hA K₀ H c D ε A B := by
      by_cases hr : B.val.rank = A.val.rank
      · exact kpSegmentsCommute_of_not_isWeaklyLinked_of_singletonBase
          hζ H hH hn hA c hc ψ hψ D hBase ε A B hr hnlink
      · exact kpSegmentsCommute_of_rank_ne hζ H hH hn hA c hc ψ hψ D ε A B hr
    have hswap : B.val.degree + A.val.degree = N := Nat.add_comm _ _
    obtain ⟨P', hP'⟩ := hCalc.exists_pair_swap A.val.degree_pos B.val.degree_pos rfl hswap
      hZA.isIrreducible hZB.isIrreducible hP
    exact (hcomm ωA ωB ZA ZB hZA hZB rfl hswap ω P P' hP hP').1
  · intro E U hw hpre hU
    constructor
    · intro J hJ
      let h := KPCuspidalSegment.degree_inter_add_degree_union hw hU hJ
      exact ⟨h, fun hZJ hZU W hW =>
        hCalc.isIrreducibleSocle_of_precedes_of_overlap crit fac head hex unique nested hw hpre hJ hU
          hZA hZB hZJ hZU rfl h hP hW⟩
    · intro hJ
      exact hCalc.isIrreducibleSocle_of_precedes_of_inter_eq_empty crit fac unique
        hZA hZB hP hw hpre hU hJ

include hH hψ in
/-- The \(Z\) formulas on the Hilbert-pairing family of Kazhdan–Patterson covers. -/
theorem kpTwoSegmentSocleProductFormulas :
    KPTwoSegmentSocleProductFormulasFor hn hA K₀ H c D ε :=
  kpTwoSegmentSocleProductFormulasFor hζ H hH hn hA c hc ψ hψ D ε
    kpSegmentSingletonBase kpMetaplecticTensorJacquetLength

end HilbertFamily

end Langlands.KazhdanPatterson
