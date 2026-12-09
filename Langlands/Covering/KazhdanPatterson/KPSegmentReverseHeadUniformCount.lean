import Langlands.Covering.KazhdanPatterson.KPSegmentConstituentsAtCharacter
import Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocleQuotient
import Langlands.Covering.KazhdanPatterson.KPSegmentPairUniformJacquet
import Langlands.Covering.KazhdanPatterson.KPSegmentPeelingIntervals

/-! # The uniform Jacquet count of the head of a reverse segment product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Classification (IsIrreducibleHead)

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
/-- The reverse product of a preceding pair of segment socles has an irreducible
head whose uniform Jacquet length is the binomial count of the overlap. -/
def KPReverseSegmentHeadUniformCountFor : Prop :=
  ∀ {A B : Seg}, A.Precedes B →
    let N := B.val.degree + A.val.degree
    ∀ (C : BlockShape N), (∀ i, C.size i = A.val.rank) →
      ∀ {ωA : Char A.val.degree} {ωB : Char B.val.degree}
        {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree},
        IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA →
        IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB →
        ∀ {ω : Char N} {P : 𝓡 N},
          IsKPPairProduct (hn := hn) (hA := hA) B.val.degree_pos A.val.degree_pos rfl ZB ZA ω P →
          ∃ W : 𝓡 N, (letI := (D N).topology; IsIrreducibleHead P.obj.representation W.obj.representation) ∧
            kpJacquetLength (𝒢 N) (D N) hn ε C W =
              ((A.val.length + B.val.length).choose (A.overlapLength B) : ℕ∞)

private theorem kpScalarPowerValue_eq_segmentScalarProduct
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {A : Seg} {ZA : 𝓡 A.val.degree} {ωA : Char A.val.degree}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA) (z : Fˣ) :
    kpScalarPowerValue ZA z = segmentScalarProduct z A :=
  (hcalc.kpScalarPowerValue_segmentSocle A.val A.property.1.1 hZA z).trans
    (A.segmentScalarProduct_eq_prod_kpBlockScalar z).symm

omit [NeZero n] in
set_option maxHeartbeats 650000 in
private theorem exists_cast_socle_kpJacquetLength_eq_one
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hAt : KPSegmentConstituentsAtScalarFor hn hA K H c D ε)
    {U : Seg} {N : ℕ} (h : U.val.degree = N) (C : BlockShape N)
    (hC : ∀ i, C.size i = U.val.rank) (ω : Char N)
    (hgen : ∀ k, ω ⟨inl (𝒢 N) k, (𝒢 N).inl_mem_center k⟩ = ε.val k)
    (hscalar : ∀ z : Fˣ, (ω ⟨scalarPowerLift (𝒢 N) n z,
      scalarPowerLift_mem_center (𝒢 N) n hA z⟩ : ℂ) = segmentScalarProduct z U) :
    ∃ Z : 𝓡 U.val.degree, IsKPSegmentSocle hn hA K H c D ε U.val
      (Eq.ndrec (motive := fun s => Char s) ω h.symm) Z ∧
      kpJacquetLength (𝒢 N) (D N) hn ε C (Eq.ndrec (motive := fun s => 𝓡 s) Z h) = 1 := by
  subst N
  let e := hAt U ω hgen hscalar
  have hZ := e.choose_spec.choose_spec.1
  exact ⟨e.choose, hZ, IsKPSegmentSocle.kpJacquetLength_eq_one hcalc (A := U) hC hZ⟩

set_option maxHeartbeats 1300000 in
/-- The reverse head occurs at the central character of the given product.
Its fine Jacquet length follows from the count for a pair of socles, or
from the single-segment count in the disjoint case. -/
theorem KPProductCalculus.reverseSegmentHeadUniformCountFor
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcalc' : KPProductCalculus hn hA K H c D ε.inverse)
    (hcrit' : KPJacquetInductionSupportCriterionFor hn hA K H c D ε.inverse)
    (hfac' : KPTensorFactorsFor hn hA K H c D ε.inverse)
    (hhead' : KPSegmentHeadSupportFor hn hA K H c D ε.inverse)
    (hex' : KPSegmentSocleExistsFor hn hA K H c D ε.inverse)
    (hUnique' : KPReducibilityExponentUnique hn hA K H c D ε.inverse)
    (hnested' : KPNestedSegmentsCommuteFor hn hA K H c D ε.inverse)
    (hdual : KPSegmentSocleContragredientFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (hAt : KPSegmentConstituentsAtScalarFor hn hA K H c D ε)
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K H c D ε) :
    KPReverseSegmentHeadUniformCountFor hn hA K H c D ε := by
  intro A B hpre N C hC ωA ωB ZA ZB hZA hZB ω P hP
  have hp := hpre
  obtain ⟨_, E, y, b, hb, hE, hB, hxy, hend, htouch⟩ := hp
  let x := E.val.start
  let a := E.val.length
  let j := (x + (a : ℤ) - y).toNat
  let k := (y + (b : ℤ) - x).toNat
  have ha : 0 < a := E.val.length_pos
  have hk : 0 < k := by dsimp only [k, x]; omega
  have hAE : A.val.rank = E.val.rank := KPSegment.rank_eq_of_support_subset hE.symm.le
  have haEq : a = A.val.length := by
    simpa only [a, KPCuspidalSegment.support_ncard] using congrArg Set.ncard hE
  have hbEq : b = B.val.length := by
    change (E.interval y b hb).val.length = B.val.length
    rw [← KPCuspidalSegment.support_ncard (E.interval y b hb), ← KPCuspidalSegment.support_ncard B, hB]
  have hJimg : A.val.support ∩ B.val.support = E.lineClass '' Set.Ico y (x + (a : ℤ)) := by
    rw [← hE, ← hB]
    exact E.interval_support_inter ha hb hxy.le hend.le
  have hjEq : A.overlapLength B = j := by
    change (A.val.support ∩ B.val.support).ncard = j
    rw [← hE, ← hB]
    exact E.overlapLength_intervals ha hb hxy.le hend.le
  let U := E.interval x k hk
  have hU : U.val.support = A.val.support ∪ B.val.support :=
    (E.interval_support_union ha hb hxy.le hend.le htouch).trans (congrArg₂ Set.union hE hB)
  have hUC : ∀ i, C.size i = U.val.rank := fun i => (hC i).trans hAE
  obtain ⟨hgen, hscalar⟩ := hcalc.pair_scalar B.val.degree_pos A.val.degree_pos rfl
    hZB.isIrreducible hZA.isIrreducible hP
  have hsc (z : Fˣ) : (ω ⟨scalarPowerLift (𝒢 N) n z,
      scalarPowerLift_mem_center (𝒢 N) n hA z⟩ : ℂ) =
        segmentScalarProduct z A * segmentScalarProduct z B := by
    exact (hscalar z).trans ((mul_comm _ _).trans (congrArg₂ (· * ·)
      (kpScalarPowerValue_eq_segmentScalarProduct hcalc hZA z)
      (kpScalarPowerValue_eq_segmentScalarProduct hcalc hZB z)))
  by_cases hj : 0 < j
  · let J := E.interval y j hj
    have hJend : y + (j : ℤ) = x + (a : ℤ) := by dsimp only [j, x, a]; omega
    have hJ : J.val.support = A.val.support ∩ B.val.support := by
      change (E.interval y j hj).val.support = _
      rw [E.interval_support_eq_image_Ico, hJend, hJimg]
    have hdeg : J.val.degree + U.val.degree = N :=
      (KPCuspidalSegment.degree_inter_add_degree_union
        (KPCuspidalSegment.isWeaklyEquivalent_of_support_eq (Δ := A) (Ξ := A) rfl) hU hJ).trans
          (Nat.add_comm _ _)
    obtain ⟨ωJ, ZJ, hZJ⟩ := hex J
    obtain ⟨ωU, ZU, hZU⟩ := hex U
    have hsc' (z : Fˣ) : (ω ⟨scalarPowerLift (𝒢 N) n z,
        scalarPowerLift_mem_center (𝒢 N) n hA z⟩ : ℂ) =
          kpScalarPowerValue ZJ z * kpScalarPowerValue ZU z :=
      (hsc z).trans ((KPCuspidalSegment.segmentScalarProduct_mul_of_support_inter_union hJ hU z).trans
        (congrArg₂ (· * ·) (kpScalarPowerValue_eq_segmentScalarProduct hcalc hZJ z).symm
          (kpScalarPowerValue_eq_segmentScalarProduct hcalc hZU z).symm))
    obtain ⟨W, hW⟩ := hcalc.exists_pair J.val.degree_pos U.val.degree_pos hdeg
      hZJ.isIrreducible hZU.isIrreducible hgen hsc'
    have hhead := hcalc'.isIrreducibleHead_of_reversed_precedes_of_overlap hcrit' hfac' hhead'
      hex' hUnique' hnested' hdual hpre hJ hU hZA hZB hZJ hZU rfl hdeg hP hW
    refine ⟨W, hhead, ?_⟩
    have hcount := IsKPPairProduct.kpJacquetLength_eq_choose hcalc hLength E.val.rank_pos
      (A := J) (B := U) rfl rfl (C := C) hUC hZJ hZU hW
    have hsum : J.val.length + U.val.length = A.val.length + B.val.length := by
      change j + k = A.val.length + B.val.length
      rw [← haEq, ← hbEq]
      dsimp only [j, k, x, a]
      omega
    rw [hcount, hsum, hjEq]
    rfl
  · have hJ : A.val.support ∩ B.val.support = ∅ := by
      rw [hJimg, Set.Ico_eq_empty (by dsimp only [j] at hj; omega), Set.image_empty]
    have hsc' (z : Fˣ) : (ω ⟨scalarPowerLift (𝒢 N) n z,
        scalarPowerLift_mem_center (𝒢 N) n hA z⟩ : ℂ) = segmentScalarProduct z U :=
      (hsc z).trans (KPCuspidalSegment.segmentScalarProduct_mul_of_support_union_disjoint hU hJ z)
    obtain ⟨hdeg, hhead⟩ := hcalc'.isIrreducibleHead_of_reversed_precedes_of_inter_eq_empty
      hcrit' hfac' hUnique' hdual hpre hU hJ hZA hZB hP
    obtain ⟨ZU, hZU, hlen⟩ := exists_cast_socle_kpJacquetLength_eq_one hcalc hAt hdeg C hUC ω hgen hsc'
    refine ⟨Eq.ndrec (motive := fun s => 𝓡 s) ZU hdeg, hhead ZU hZU, ?_⟩
    rw [hlen, hjEq, show j = 0 by omega, Nat.choose_zero_right, Nat.cast_one]

end Langlands.KazhdanPatterson
