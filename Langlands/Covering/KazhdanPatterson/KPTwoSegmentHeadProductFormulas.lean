import Langlands.Covering.KazhdanPatterson.KPSegmentForwardHeadProductLengthTwo
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadSingletonBase
import Langlands.Covering.KazhdanPatterson.KPSegmentWeaklyLinkedLengthTwo
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductDuality
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorJacquetLengthProof

/-! # The two-segment product formulas for segment cosocles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Classification (IsIrreducibleHead)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

set_option hygiene false in
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

set_option hygiene false in
local notation "Pair" => IsKPPairProduct (hn := hn) (hA := hA)
  (K := K) (H := H) (c := c) (D := D) (ε := ε)

variable (hn hA K H c D ε) in
/-- The length, irreducibility and cosocle formulas for products of segment cosocles
at a prescribed compatible central character. -/
def KPTwoSegmentHeadProductFormulasFor : Prop :=
  ∀ (A B : Seg), let N := A.val.degree + B.val.degree
    ∀ {ωA : Char A.val.degree} {ωB : Char B.val.degree}
      {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree},
      IsKPSegmentHead hn hA K H c D ε A.val ωA LA →
      IsKPSegmentHead hn hA K H c D ε B.val ωB LB →
      ∀ {ω : Char N} {P : 𝓡 N},
        Pair A.val.degree_pos B.val.degree_pos rfl LA LB ω P →
        (A.IsWeaklyLinked B → (letI := (D N).topology; repLength P.obj.representation = 2)) ∧
        (¬ A.IsWeaklyLinked B → (letI := (D N).topology; P.obj.IsIrreducible)) ∧
        ∀ {E U : Seg}, A.IsWeaklyEquivalent E → E.Precedes B →
          U.val.support = E.val.support ∪ B.val.support →
          (∀ J : Seg, J.val.support = E.val.support ∩ B.val.support →
            ∃ h : J.val.degree + U.val.degree = N,
              ∀ {ωJ : Char J.val.degree} {ωU : Char U.val.degree}
                {LJ : 𝓡 J.val.degree} {LU : 𝓡 U.val.degree},
                IsKPSegmentHead hn hA K H c D ε J.val ωJ LJ →
                IsKPSegmentHead hn hA K H c D ε U.val ωU LU →
                ∀ W : 𝓡 N, Pair J.val.degree_pos U.val.degree_pos h LJ LU ω W →
                  letI := (D N).topology
                  IsIrreducibleHead P.obj.representation W.obj.representation) ∧
          (E.val.support ∩ B.val.support = ∅ →
            ∃ h : U.val.degree = N,
              ∀ LU : 𝓡 U.val.degree,
                IsKPSegmentHead hn hA K H c D ε U.val (Eq.ndrec (motive := fun s => Char s) ω h.symm) LU →
                letI := (D N).topology
                IsIrreducibleHead P.obj.representation (Eq.ndrec (motive := fun s => 𝓡 s) LU h).obj.representation)

set_option maxHeartbeats 300000 in
private theorem IsKPPairProduct.repLength_eq_two_of_reverse_precedes_heads
    (hForward : KPForwardSegmentHeadProductLengthTwoFor hn hA K H c D ε.inverse)
    (hDual : ∀ A : Seg, KPSegmentContragredientFormulas hn hA K H c D ε A)
    {A B : Seg} (hpre : B.Precedes A)
    {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree}
    (hLA : IsKPSegmentHead hn hA K H c D ε A.val ωA LA)
    (hLB : IsKPSegmentHead hn hA K H c D ε B.val ωB LB)
    {N : ℕ} (h : A.val.degree + B.val.degree = N) {ω : Char N} {P : 𝓡 N}
    (hP : Pair A.val.degree_pos B.val.degree_pos h LA LB ω P) :
    letI := (D N).topology
    repLength P.obj.representation = 2 := by
  let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
  let _ : IsTopologicalGroup (𝒢 N).Extension := (D N).isTopologicalGroup
  have hPv := IsKPPairProduct.contragredient hP
    (IsKPSegmentHead.isAdmissible A hLA) (IsKPSegmentHead.isAdmissible B hLB)
    hLA.isIrreducible hLB.isIrreducible
  have hlen := hForward hpre.contragredient ((hDual A).2 ωA |>.2.2 LA hLA)
    ((hDual B).2 ωB |>.2.2 LB hLB) h hPv.1
  exact (SmoothRep.repLength_contragredient_eq_two_iff
    (kpCover_compactOpenCofinal (𝒢 N) (D N)) P.obj hPv.2).mp hlen

set_option maxHeartbeats 550000 in
/-- Weak linkage gives length two in either order. The reverse order is handled by
applying the forward result to the dual segments with the inverse coefficient character. -/
theorem IsKPPairProduct.repLength_eq_two_of_weaklyLinked_cosocles
    [NeZero n]
    (hForward : KPForwardSegmentHeadProductLengthTwoFor hn hA K H c D ε)
    (hForward' : KPForwardSegmentHeadProductLengthTwoFor hn hA K H c D ε.inverse)
    (hDual : ∀ A : Seg, KPSegmentContragredientFormulas hn hA K H c D ε A)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {A B : Seg} (hlink : A.IsWeaklyLinked B)
    {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree}
    (hLA : IsKPSegmentHead hn hA K H c D ε A.val ωA LA)
    (hLB : IsKPSegmentHead hn hA K H c D ε B.val ωB LB)
    {N : ℕ} (h : A.val.degree + B.val.degree = N) {ω : Char N} {P : 𝓡 N}
    (hP : Pair A.val.degree_pos B.val.degree_pos h LA LB ω P) :
    letI := (D N).topology
    repLength P.obj.representation = 2 := by
  rcases hlink.weaklyPrecedes_or_weaklyPrecedes hUnique with ⟨A', hAA', hpre⟩ | ⟨B', hBB', hpre⟩
  · have h' : A'.val.degree + B.val.degree = N :=
      (congrArg (· + B.val.degree) hAA'.degree_eq).symm.trans h
    have hLA' := (hAA'.constituents hUnique ωA LA).2 hLA
    have hP' := IsKPInducedProduct.pair_transport A'.val.degree_pos B.val.degree_pos h'
      hAA'.degree_eq rfl (rfl : N = N) (rfl : N = N) hP
    exact hForward hpre hLA' hLB h' hP'
  · have h' : A.val.degree + B'.val.degree = N :=
      (congrArg (A.val.degree + ·) hBB'.degree_eq).symm.trans h
    have hLB' := (hBB'.constituents hUnique ωB LB).2 hLB
    have hP' := IsKPInducedProduct.pair_transport A.val.degree_pos B'.val.degree_pos h'
      rfl hBB'.degree_eq (rfl : N = N) (rfl : N = N) hP
    exact IsKPPairProduct.repLength_eq_two_of_reverse_precedes_heads hForward' hDual hpre hLA hLB' h' hP'

end General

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
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K₀ H c D ε

include hH hψ in
set_option maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_segmentHead_hilbertFamily (A : Seg) :
    ∃ (ω : Char A.val.degree) (L : 𝓡 A.val.degree), IsKPSegmentHead hn hA K₀ H c D ε A.val ω L := by
  have h : ∃ (ω : Char A.val.degree) (Z L : 𝓡 A.val.degree),
      IsKPSegmentSocle hn hA K₀ H c D ε A.val ω Z ∧ IsKPSegmentHead hn hA K₀ H c D ε A.val ω L :=
    KPCuspidalSegment.exists_socle_head_hilbertFamily (F := F) (n := n)
      hζ H hH hn hA c hc ψ hψ D ε (kpSegmentSocleHead : KPSegmentSocleHeadStatement.{u}) A
  exact ⟨h.choose, h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.2⟩

include hH hψ in
set_option maxHeartbeats 550000 in
private theorem kpForwardSegmentHeadProductLengthTwo_of_near
    (hnear : KPNearNestedHeadCommuteFor hn hA K₀ H c D) :
    KPForwardSegmentHeadProductLengthTwoFor hn hA K₀ H c D ε := by
  let hcalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct
    F n hζ hn hA H hH c hc ψ hψ D ε
  have hcrit := kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion
    F n hζ hn hA H hH c hc ψ hψ D ε
  have hfac : KPTensorFactorsFor hn hA K₀ H c D ε :=
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε
  have hUnique : KPReducibilityExponentUnique hn hA K₀ H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  have hSocle : KPForwardSegmentHeadSocleFor hn hA K₀ H c D ε :=
    kpForwardSegmentHeadSocle hζ H hH hn hA c hc ψ hψ D ε hcrit hfac hUnique
  have hrev : KPHeadIsReversedSocle hn hA K₀ H c D ε :=
    kpHeadIsReversedSocle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hLength : KPMetaplecticTensorJacquetLengthFor hn hA K₀ H c D ε :=
    kpMetaplecticTensorJacquetLength.for_family hζ hH hc ψ hψ D ε
  have hAt : KPSegmentConstituentsAtScalarFor hn hA K₀ H c D ε :=
    kpSegmentSocleHead.constituentsAtScalarFor hζ H hH hn hA c hc ψ hψ D ε hcalc
  have hnest : KPNestedSegmentHeadsCommuteFor hn hA K₀ H c D ε :=
    kpNestedSegmentHeadsCommuteFor_of_near hζ H hH hn hA c hc ψ hψ D hnear ε
  have hex := exists_segmentHead_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hHead : KPForwardSegmentHeadUniformCountFor H hn hA c hc ψ D ε :=
    kpForwardSegmentHeadUniformCountFor H hn hA c hc ψ D ε hcalc hrev hAt hex
      (kpOverlappingSegmentHeadFor hζ H hH hn hA c hc ψ hψ D ε hcalc hcrit hfac hUnique hnest)
      (hcalc.isIrreducibleHead_of_precedes_of_inter_eq_empty hUnique) hLength
  have hBound (m : ℕ) : KPForwardSegmentSocleUniformBoundAt H hn hA c hc ψ D ε m :=
    kpForwardSegmentSocleUniformBoundAt hζ H hH hn hA c hc ψ hψ D ε hcalc hcrit hfac hUnique hex hLength m
  intro A B hpre ωA ωB LA LB hLA hLB N h ω P hP
  exact kpForwardSegmentHeadProductLengthTwoFor H hn hA c hc ψ D ε hcalc hrev hSocle hBound hHead hLength
    hpre hLA hLB h hP

include hH hψ in
set_option maxHeartbeats 500000 in
/-- The cosocle part of Kaplan–Lapid–Zou Proposition 7.4 on the Hilbert-pairing family,
given the three singleton commutation cases. -/
theorem kpTwoSegmentHeadProductFormulasFor
    (hbase : KPHeadSingletonBaseFor H hn hA c hc ψ D) :
    KPTwoSegmentHeadProductFormulasFor hn hA K₀ H c D ε := by
  let hcalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct
    F n hζ hn hA H hH c hc ψ hψ D ε
  have hcrit := kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion
    F n hζ hn hA H hH c hc ψ hψ D ε
  have hfac : KPTensorFactorsFor hn hA K₀ H c D ε :=
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε
  have hUnique : KPReducibilityExponentUnique hn hA K₀ H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  have hnear : KPNearNestedHeadCommuteFor hn hA K₀ H c D :=
    kpNearNestedHeadCommuteFor_of_singletonBase hζ H hH hn hA c hc ψ hψ D hbase
  have hnest : KPNestedSegmentHeadsCommuteFor hn hA K₀ H c D ε :=
    kpNestedSegmentHeadsCommuteFor_of_near hζ H hH hn hA c hc ψ hψ D hnear ε
  have hOver : KPOverlappingSegmentHeadFor H hn hA c hc ψ D ε :=
    kpOverlappingSegmentHeadFor hζ H hH hn hA c hc ψ hψ D ε hcalc hcrit hfac hUnique hnest
  have hForward : KPForwardSegmentHeadProductLengthTwoFor hn hA K₀ H c D ε :=
    kpForwardSegmentHeadProductLengthTwo_of_near hζ H hH hn hA c hc ψ hψ D ε hnear
  have hForward' : KPForwardSegmentHeadProductLengthTwoFor hn hA K₀ H c D ε.inverse :=
    kpForwardSegmentHeadProductLengthTwo_of_near hζ H hH hn hA c hc ψ hψ D ε.inverse hnear
  have hDual : ∀ A : Seg, KPSegmentContragredientFormulas hn hA K₀ H c D ε A :=
    kpSegmentContragredientStatement F n hζ hn hA H hH c hc ψ hψ D ε
  intro A B N ωA ωB LA LB hLA hLB ω P hP
  refine ⟨fun hlink => IsKPPairProduct.repLength_eq_two_of_weaklyLinked_cosocles
    hForward hForward' hDual hUnique hlink hLA hLB rfl hP, ?_, ?_⟩
  · intro hnlink
    have hcomm := kpSegmentHeadsCommute_of_not_isWeaklyLinked_of_near
      hζ H hH hn hA c hc ψ hψ D hnear ε A B hnlink
    exact (hcomm ωA ωB LA LB hLA hLB rfl ω P hP).1
  · intro E U hw hpre hU
    constructor
    · intro J hJ
      let h := KPCuspidalSegment.degree_inter_add_degree_union hw hU hJ
      refine ⟨h, fun hLJ hLU W hW => ?_⟩
      have hresult := hOver hw hpre hJ hU hLA hLB hLJ hLU rfl hP
      exact hresult.choose_spec W hW
    · intro hJ
      exact hcalc.isIrreducibleHead_of_precedes_of_inter_eq_empty hUnique hLA hLB hP hw hpre hU hJ

end Langlands.KazhdanPatterson
