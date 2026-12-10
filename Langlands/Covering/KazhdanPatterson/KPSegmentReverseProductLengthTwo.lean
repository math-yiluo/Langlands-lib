import Langlands.Covering.KazhdanPatterson.KPSegmentReverseHeadUniformCount
import Langlands.Covering.KazhdanPatterson.KPSegmentReverseSocleUniformBound

/-! # Length two for the reverse product of preceding segment socles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Classification (IsIrreducibleSocle)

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
/-- The reverse product of segment socles for any pair in precedence order
has composition length two. -/
def KPReverseSegmentProductLengthTwoFor : Prop :=
  ∀ {A B : Seg}, A.Precedes B →
    ∀ {ωA : Char A.val.degree} {ωB : Char B.val.degree}
      {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree},
      IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA →
      IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB →
      ∀ {N : ℕ} (h : B.val.degree + A.val.degree = N) {ω : Char N} {P : 𝓡 N},
        IsKPPairProduct (hn := hn) (hA := hA) B.val.degree_pos A.val.degree_pos h ZB ZA ω P →
        letI := (D N).topology; repLength P.obj.representation = 2

set_option maxHeartbeats 1300000 in
/-- The reverse socle bound transports from the common-line presentations to
the original pair, with the original ambient central character and degree. -/
theorem KPReverseSegmentSocleUniformBoundAt.of_precedes
    (hBound : ∀ m, KPReverseSegmentSocleUniformBoundAt hn hA K H c D ε m)
    {A B : Seg} (hpre : A.Precedes B) {N : ℕ} (h : B.val.degree + A.val.degree = N)
    (C : BlockShape N) (hC : ∀ i, C.size i = A.val.rank)
    {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
    (hZB : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB)
    {ω : Char N} {P S : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) B.val.degree_pos A.val.degree_pos h ZB ZA ω P)
    (hS : letI := (D N).topology; IsIrreducibleSocle P.obj.representation S.obj.representation) :
    ((((A.val.length + B.val.length).choose A.val.length -
      (A.val.length + B.val.length).choose (A.overlapLength B)) : ℕ) : ℕ∞) ≤
      kpJacquetLength (𝒢 N) (D N) hn ε C S := by
  obtain ⟨_, E, y, b, hb, hE, hBE, hxy, hend, htouch⟩ := hpre
  let A' := E.interval E.val.start E.val.length E.val.length_pos
  let B' := E.interval y b hb
  have hAeq : A.val.support = A'.val.support := hE.symm
  have hBeq : B.val.support = B'.val.support := hBE.symm
  have hAr := KPSegment.rank_eq_of_support_subset hAeq.le
  have hBr := KPSegment.rank_eq_of_support_subset hBeq.le
  have hAl : A.val.length = A'.val.length := by
    rw [← KPCuspidalSegment.support_ncard A, ← KPCuspidalSegment.support_ncard A', hAeq]
  have hBl : B.val.length = B'.val.length := by
    rw [← KPCuspidalSegment.support_ncard B, ← KPCuspidalSegment.support_ncard B', hBeq]
  let dA : A.val.degree = A'.val.degree := congrArg₂ Nat.mul hAl hAr
  let dB : B.val.degree = B'.val.degree := congrArg₂ Nat.mul hBl hBr
  have h' : B'.val.degree + A'.val.degree = N := (congrArg₂ Nat.add dB dA).symm.trans h
  have hZA' := (A.constituents_of_support_eq A' hAr hAl hAeq ωA ZA).1 hZA
  have hZB' := (B.constituents_of_support_eq B' hBr hBl hBeq ωB ZB).1 hZB
  have hP' := IsKPInducedProduct.pair_transport B'.val.degree_pos A'.val.degree_pos h'
    dB dA (rfl : N = N) (rfl : N = N) hP
  have hC' (i : Fin C.length) : C.size i = E.val.rank := (hC i).trans hAr
  have hres := hBound (E.val.length + b) E E.val.length_pos hb hxy hend htouch rfl
    h' C hC' hZA' hZB' hP' hS
  have hjEq : A.overlapLength B = (E.val.start + (E.val.length : ℤ) - y).toNat := by
    change (A.val.support ∩ B.val.support).ncard = _
    rw [hAeq, hBeq]
    exact E.overlapLength_intervals E.val.length_pos hb hxy.le hend.le
  rw [hAl, hBl, hjEq]
  exact hres

set_option maxHeartbeats 850000 in
/-- The socle bound and head count exhaust the uniform Jacquet length and
therefore give composition length two. -/
theorem KPProductCalculus.reverseSegmentProductLengthTwoFor
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hheadSupp : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hBound : ∀ m, KPReverseSegmentSocleUniformBoundAt hn hA K H c D ε m)
    (hHead : KPReverseSegmentHeadUniformCountFor hn hA K H c D ε)
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K H c D ε) :
    KPReverseSegmentProductLengthTwoFor hn hA K H c D ε := by
  intro A B hpre ωA ωB ZA ZB hZA hZB N h ω P hP
  subst N
  let N := B.val.degree + A.val.degree
  let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
  have hrank : B.val.rank = A.val.rank := by
    obtain ⟨_, E, y, b, hb, hE, hB, -⟩ := hpre
    have hBr : B.val.rank = (E.interval y b hb).val.rank :=
      KPSegment.rank_eq_of_support_subset hB.symm.le
    have hEr : E.val.rank = A.val.rank := KPSegment.rank_eq_of_support_subset hE.le
    exact hBr.trans hEr
  let C : BlockShape N :=
    { length := A.val.length + B.val.length
      size := fun _ => A.val.rank
      positive := fun _ => A.val.rank_pos
      sum_eq := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N, KPSegment.degree]
        change (A.val.length + B.val.length) * A.val.rank =
          B.val.length * B.val.rank + A.val.length * A.val.rank
        rw [hrank, Nat.add_comm A.val.length B.val.length, Nat.add_mul] }
  have hC (i : Fin C.length) : C.size i = A.val.rank := rfl
  let eS := IsKPPairProduct.exists_isIrreducibleSocle_of_reversed_precedes
    hcrit hfac hheadSupp hUnique hpre hZA hZB rfl hP
  let S := eS.choose
  have hS := eS.choose_spec
  let eW := hHead hpre C hC hZA hZB hP
  let W := eW.choose
  have hW := eW.choose_spec.1
  have hWlen := eW.choose_spec.2
  have hSlen := KPReverseSegmentSocleUniformBoundAt.of_precedes hBound hpre rfl
    C hC hZA hZB hP hS
  let p := (A.val.length + B.val.length).choose A.val.length
  let w := (A.val.length + B.val.length).choose (A.overlapLength B)
  have hPlen : kpJacquetLength (𝒢 N) (D N) hn ε C P = (p : ℕ∞) := by
    have hc := IsKPPairProduct.kpJacquetLength_eq_choose hcalc hLength A.val.rank_pos
      (A := B) (B := A) hrank rfl hC hZB hZA hP
    rw [hc, Nat.choose_symm_add, Nat.add_comm B.val.length A.val.length]
  have hwp : w < p := choose_overlap_lt_pair hpre.overlapLength_lt.1 hpre.overlapLength_lt.2
  have hdiff : ((p - w : ℕ) : ℕ∞) + (w : ℕ∞) = (p : ℕ∞) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hwp.le]
  have hproper : kpJacquetLength (𝒢 N) (D N) hn ε C W < kpJacquetLength (𝒢 N) (D N) hn ε C P := by
    change kpJacquetLength (𝒢 N) (D N) hn ε C eW.choose < _
    rw [hWlen, hPlen]
    exact ENat.natCast_lt_natCast.mpr hwp
  have hfin : kpJacquetLength (𝒢 N) (D N) hn ε C P ≠ ⊤ := by
    rw [hPlen]
    exact ENat.natCast_ne_top p
  have htotal : kpJacquetLength (𝒢 N) (D N) hn ε C P ≤
      kpJacquetLength (𝒢 N) (D N) hn ε C S + kpJacquetLength (𝒢 N) (D N) hn ε C W :=
    (hPlen.trans hdiff.symm).trans_le (add_le_add hSlen hWlen.symm.le)
  exact IsKPPairProduct.repLength_eq_two_of_uniformJacquet_bound hcalc A.val.rank_pos
    (A := B) (B := A) hrank rfl hC hZB hZA hP hS hW hfin hproper htotal

end Langlands.KazhdanPatterson
