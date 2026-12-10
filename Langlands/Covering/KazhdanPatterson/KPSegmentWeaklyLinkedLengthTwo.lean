import Langlands.Covering.KazhdanPatterson.KPSegmentReverseProductLengthTwo
import Langlands.Covering.KazhdanPatterson.KPSegmentWeakLinkOrientation
import Langlands.Representation.Smooth.Contragredient.FiniteLengthProof

/-! # Length two for weakly linked segment socle products -/

noncomputable section

namespace Langlands

universe uG uV

section Smooth

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

set_option maxHeartbeats 650000 in
/-- The smooth contragredient of an admissible representation of length two
has length two. -/
theorem SmoothRep.repLength_contragredient_eq_two_of_eq_two
    (hG : CompactOpenCofinal G) (P : SmoothRep.{0, uG, uV} ℂ G) (hP : P.IsAdmissible)
    (hlen : repLength P.representation = 2) :
    repLength P.contragredient.representation = 2 := by
  have hPf : P.HasFiniteLength := (Derivative.hasFiniteLength_iff_repLength_ne_top _).mpr (by
    rw [hlen]
    norm_num)
  let _ : Nontrivial P := repLength_pos_iff.mp (by rw [hlen]; norm_num)
  obtain ⟨S, hSi, j₀, hj⟩ := Classification.SegmentHeadSupport.exists_irreducible_subrepresentation hPf
  let j := SmoothRep.hom j₀
  let Q := P.quotient j.range
  let q := SmoothRep.hom (SmoothRep.mkQ P j.range)
  have hq : Function.Surjective q := SmoothRep.mkQ_surjective P j.range
  have hjq : LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap :=
    (Submodule.ker_mkQ j.range.toSubmodule).symm
  have hsum : repLength P.representation = 1 + repLength Q.representation :=
    (repLength_eq_add_of_exact j q hj hq hjq).trans
      (congrArg (· + repLength Q.representation) (repLength_eq_one_iff.mpr hSi))
  have hQf : repLength Q.representation ≠ ⊤ := by
    intro h
    rw [hlen, h, add_top] at hsum
    norm_num at hsum
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hQf
  have hk₁ : k = 1 := by
    rw [hlen, ← hk] at hsum
    have hnat : 2 = 1 + k := by exact_mod_cast hsum
    omega
  have hQi : Q.IsIrreducible := repLength_eq_one_iff.mp (hk.symm.trans (by simp [hk₁]))
  obtain ⟨hSa, hQa⟩ := (isAdmissible_iff_of_shortExact hG j q hj hq hjq hP.1).mp hP
  have hSv := (SmoothRep.isIrreducible_contragredient_iff hG S hSa).mpr hSi
  have hQv := (SmoothRep.isIrreducible_contragredient_iff hG Q hQa).mpr hQi
  let jv := contragredientMap q
  let qv := contragredientMap j
  have hjv : Function.Injective jv := contragredientMap_injective_of_surjective q hq
  have hqv : Function.Surjective qv :=
    contragredientMap_surjective_of_injective_of_compact_cofinal hG hSa.1 hP.1 j hj
  have hjqv : LinearMap.range jv.toLinearMap = LinearMap.ker qv.toLinearMap :=
    (LinearMap.exact_iff.mp
      (contragredientMap_exact_of_surjective j q (LinearMap.exact_iff.mpr hjq.symm) hq)).symm
  refine (repLength_eq_add_of_exact jv qv hjv hqv hjqv).trans ?_
  change repLength Q.contragredient.representation + repLength S.contragredient.representation = 2
  rw [repLength_eq_one_iff.mpr hQv, repLength_eq_one_iff.mpr hSv]
  norm_num

/-- Length two is reflected by the smooth dual on admissible representations. -/
theorem SmoothRep.repLength_contragredient_eq_two_iff
    (hG : CompactOpenCofinal G) (P : SmoothRep.{0, uG, uV} ℂ G) (hP : P.IsAdmissible) :
    repLength P.contragredient.representation = 2 ↔ repLength P.representation = 2 := by
  refine ⟨fun h => ?_, SmoothRep.repLength_contragredient_eq_two_of_eq_two hG P hP⟩
  have hPv := (SmoothRep.isAdmissible_contragredient_iff hG P).mpr hP
  exact (repLength_congr (SmoothRep.equivOfIso (SmoothRep.bidualIso hG P hP))).trans
    (SmoothRep.repLength_contragredient_eq_two_of_eq_two hG P.contragredient hPv h)

end Smooth

namespace KazhdanPatterson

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
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

variable (hn hA K H c D ε) in
omit [NeZero n] in
/-- At any compatible character, a product of the socles of weakly linked
segments has length two. -/
def KPWeaklyLinkedSocleProductLengthTwoFor : Prop :=
  ∀ {A B : Seg}, A.IsWeaklyLinked B →
    ∀ {ωA : Char A.val.degree} {ωB : Char B.val.degree}
      {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree},
      IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA →
      IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB →
      ∀ {N : ℕ} (h : A.val.degree + B.val.degree = N) {ω : Char N} {P : 𝓡 N},
        IsKPPairProduct (hn := hn) (hA := hA) A.val.degree_pos B.val.degree_pos h ZA ZB ω P →
        letI := (D N).topology; repLength P.obj.representation = 2

omit [NeZero n] in
set_option maxHeartbeats 850000 in
/-- A forward product of preceding segment socles is dual to a reverse
product for the inverse genuine character. -/
theorem IsKPPairProduct.repLength_eq_two_of_precedes
    (hRev : KPReverseSegmentProductLengthTwoFor hn hA K H c D ε.inverse)
    (hDual : KPSegmentSocleContragredientFor hn hA K H c D ε)
    {A B : Seg} (hpre : A.Precedes B)
    {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
    (hZB : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB)
    {N : ℕ} (h : A.val.degree + B.val.degree = N) {ω : Char N} {P : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) A.val.degree_pos B.val.degree_pos h ZA ZB ω P) :
    letI := (D N).topology
    repLength P.obj.representation = 2 := by
  let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
  let _ : IsTopologicalGroup (𝒢 N).Extension := (D N).isTopologicalGroup
  have hPv := IsKPPairProduct.contragredient hP
    (IsKPSegmentSocle.isAdmissible A hZA) (IsKPSegmentSocle.isAdmissible B hZB)
    hZA.isIrreducible hZB.isIrreducible
  have hlen := hRev hpre.contragredient (hDual B ωB ZB hZB) (hDual A ωA ZA hZA) h hPv.1
  exact (SmoothRep.repLength_contragredient_eq_two_iff
    (kpCover_compactOpenCofinal (𝒢 N) (D N)) P.obj hPv.2).mp hlen

set_option maxHeartbeats 1300000 in
/-- Weak precedence in either direction reduces the length computation to
one of the two product orders for actually preceding presentations. -/
theorem KPWeaklyLinkedSocleProductLengthTwoFor.of_reverse
    (hRev : KPReverseSegmentProductLengthTwoFor hn hA K H c D ε)
    (hRev' : KPReverseSegmentProductLengthTwoFor hn hA K H c D ε.inverse)
    (hDual : KPSegmentSocleContragredientFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) :
    KPWeaklyLinkedSocleProductLengthTwoFor hn hA K H c D ε := by
  intro A B hlink ωA ωB ZA ZB hZA hZB N h ω P hP
  rcases hlink.weaklyPrecedes_or_weaklyPrecedes hUnique with ⟨A', hAA', hpre⟩ | ⟨B', hBB', hpre⟩
  · have h' : A'.val.degree + B.val.degree = N :=
      (congrArg (· + B.val.degree) hAA'.degree_eq).symm.trans h
    have hZA' := (hAA'.constituents hUnique ωA ZA).1 hZA
    have hP' := IsKPInducedProduct.pair_transport A'.val.degree_pos B.val.degree_pos h'
      hAA'.degree_eq rfl (rfl : N = N) (rfl : N = N) hP
    exact IsKPPairProduct.repLength_eq_two_of_precedes hRev' hDual hpre hZA' hZB h' hP'
  · have h' : A.val.degree + B'.val.degree = N :=
      (congrArg (A.val.degree + ·) hBB'.degree_eq).symm.trans h
    have hZB' := (hBB'.constituents hUnique ωB ZB).1 hZB
    have hP' := IsKPInducedProduct.pair_transport A.val.degree_pos B'.val.degree_pos h'
      rfl hBB'.degree_eq (rfl : N = N) (rfl : N = N) hP
    exact hRev hpre hZB' hZA h' hP'

end KazhdanPatterson

end Langlands
