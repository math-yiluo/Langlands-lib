import Langlands.Covering.KazhdanPatterson.KPSegmentConstituentsAtCharacter
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadPairUniformJacquet
import Langlands.Covering.KazhdanPatterson.KPSegmentLinkedHeadJuxtaposed
import Langlands.Covering.KazhdanPatterson.KPSegmentLinkedHeadOverlap
import Langlands.Covering.KazhdanPatterson.KPSegmentPeelingIntervals
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCoarseCompatibility

/-! # The uniform Jacquet count of the head of a preceding cosocle product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Langlands.Classification (IsIrreducibleHead)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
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

set_option hygiene false in
local notation "Scalar" => kpScalarPowerValue (K := K₀) (H := H) (c := c) (D := D) (ε := ε)

omit [NeZero n] in
/-- The product of two segment cosocles in precedence order has irreducible
head with uniform Jacquet length given by the overlap binomial count. -/
def KPForwardSegmentHeadUniformCountFor : Prop :=
  ∀ {A B : Seg}, A.Precedes B →
    let N := A.val.degree + B.val.degree
    ∀ (C : BlockShape N), (∀ i, C.size i = A.val.rank) →
      ∀ {ωA : Char A.val.degree} {ωB : Char B.val.degree}
        {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree},
        IsKPSegmentHead hn hA K₀ H c D ε A.val ωA LA →
        IsKPSegmentHead hn hA K₀ H c D ε B.val ωB LB →
        ∀ {ω : Char N} {P : 𝓡 N},
          IsKPPairProduct (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D) (ε := ε)
            A.val.degree_pos B.val.degree_pos rfl LA LB ω P →
          ∃ W : 𝓡 N, (letI := (D N).topology; IsIrreducibleHead P.obj.representation W.obj.representation) ∧
            kpJacquetLength (𝒢 N) (D N) hn ε C W =
              ((A.val.length + B.val.length).choose (A.overlapLength B) : ℕ∞)

omit [NeZero n] in
set_option maxHeartbeats 650000 in
private theorem exists_cast_head_kpJacquetLength_eq_one
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hrev : KPHeadIsReversedSocle hn hA K₀ H c D ε)
    (hAt : KPSegmentConstituentsAtScalarFor hn hA K₀ H c D ε)
    {U : Seg} {N : ℕ} (h : U.val.degree = N) (C : BlockShape N)
    (hC : ∀ i, C.size i = U.val.rank) (ω : Char N)
    (hgen : ∀ k, ω ⟨inl (𝒢 N) k, (𝒢 N).inl_mem_center k⟩ = ε.val k)
    (hscalar : ∀ z : Fˣ, (ω ⟨scalarPowerLift (𝒢 N) n z,
      scalarPowerLift_mem_center (𝒢 N) n hA z⟩ : ℂ) = segmentScalarProduct z U) :
    ∃ L : 𝓡 U.val.degree, IsKPSegmentHead hn hA K₀ H c D ε U.val
      (Eq.ndrec (motive := fun s => Char s) ω h.symm) L ∧
      kpJacquetLength (𝒢 N) (D N) hn ε C (Eq.ndrec (motive := fun s => 𝓡 s) L h) = 1 := by
  subst N
  let e := hAt U ω hgen hscalar
  have hL := e.choose_spec.choose_spec.2
  exact ⟨e.choose_spec.choose, hL, IsKPSegmentHead.kpJacquetLength_eq_one hcalc hrev hC hL⟩

private theorem head_scalarPowerValue_eq_segmentScalarProduct
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    {A : Seg} {ω : Char A.val.degree} {L : 𝓡 A.val.degree}
    (hL : IsKPSegmentHead hn hA K₀ H c D ε A.val ω L) (z : Fˣ) :
    Scalar L z = segmentScalarProduct z A := by
  obtain ⟨m, hm⟩ := hcalc.mapData A.val.degree A.val.degree_pos A.val.shape
  exact (A.val.kpScalarPowerValue_of_head A.property.1.1 m hm hcalc.skew hcalc.radical
    (hcalc.torus _) ω L hL z).trans (A.segmentScalarProduct_eq_prod_kpBlockScalar z).symm

set_option maxHeartbeats 1500000 in
/-- The head formulas and uniform Jacquet counts at the given outer
character give the overlap binomial count. -/
theorem kpForwardSegmentHeadUniformCountFor
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hrev : KPHeadIsReversedSocle hn hA K₀ H c D ε)
    (hAt : KPSegmentConstituentsAtScalarFor hn hA K₀ H c D ε)
    (hex : ∀ A : Seg, ∃ (ω : Char A.val.degree) (L : 𝓡 A.val.degree),
      IsKPSegmentHead hn hA K₀ H c D ε A.val ω L)
    (hOverlap : KPOverlappingSegmentHeadFor H hn hA c hc ψ D ε)
    (hJuxt : KPJuxtaposedSegmentHeadFor hn hA K₀ H c D ε)
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K₀ H c D ε) :
    KPForwardSegmentHeadUniformCountFor H hn hA c hc ψ D ε := by
  intro A B hpre N C hC ωA ωB LA LB hLA hLB ω P hP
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
  have hw : A.IsWeaklyEquivalent A :=
    KPCuspidalSegment.isWeaklyEquivalent_of_support_eq (Δ := A) (Ξ := A) rfl
  have hLAi := hLA.choose_spec.choose_spec.2.1
  have hLBi := hLB.choose_spec.choose_spec.2.1
  have hPS := hcalc.pair_scalar A.val.degree_pos B.val.degree_pos rfl hLAi hLBi hP
  obtain ⟨hgen, hscalar⟩ := hPS
  have hsc (z : Fˣ) : (ω ⟨scalarPowerLift (𝒢 N) n z,
      scalarPowerLift_mem_center (𝒢 N) n hA z⟩ : ℂ) =
        segmentScalarProduct z A * segmentScalarProduct z B :=
    (hscalar z).trans (congrArg₂ (· * ·)
      (head_scalarPowerValue_eq_segmentScalarProduct H hn hA c hc ψ D ε hcalc hLA z)
      (head_scalarPowerValue_eq_segmentScalarProduct H hn hA c hc ψ D ε hcalc hLB z))
  by_cases hj : 0 < j
  · let J := E.interval y j hj
    have hJend : y + (j : ℤ) = x + (a : ℤ) := by dsimp only [j, x, a]; omega
    have hJ : J.val.support = A.val.support ∩ B.val.support := by
      change (E.interval y j hj).val.support = _
      rw [E.interval_support_eq_image_Ico, hJend, hJimg]
    obtain ⟨ωJ, LJ, hLJ⟩ := hex J
    obtain ⟨ωU, LU, hLU⟩ := hex U
    obtain ⟨hdeg, hhead⟩ := hOverlap hw hpre hJ hU hLA hLB hLJ hLU rfl hP
    have hsc' (z : Fˣ) : (ω ⟨scalarPowerLift (𝒢 N) n z,
        scalarPowerLift_mem_center (𝒢 N) n hA z⟩ : ℂ) =
          Scalar LJ z * Scalar LU z :=
      (hsc z).trans ((KPCuspidalSegment.segmentScalarProduct_mul_of_support_inter_union hJ hU z).trans
        (congrArg₂ (· * ·)
          (head_scalarPowerValue_eq_segmentScalarProduct H hn hA c hc ψ D ε hcalc hLJ z).symm
          (head_scalarPowerValue_eq_segmentScalarProduct H hn hA c hc ψ D ε hcalc hLU z).symm))
    have hLJi := hLJ.choose_spec.choose_spec.2.1
    have hLUi := hLU.choose_spec.choose_spec.2.1
    have hExists := hcalc.exists_pair J.val.degree_pos U.val.degree_pos hdeg hLJi hLUi hgen hsc'
    obtain ⟨W, hW⟩ := hExists
    refine ⟨W, hhead W hW, ?_⟩
    have hcount := IsKPPairProduct.kpJacquetLength_eq_choose_of_segmentHeads hcalc hrev hLength
      E.val.rank_pos (A := J) (B := U) rfl rfl (C := C) hUC hLJ hLU hW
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
    obtain ⟨hdeg, hhead⟩ := hJuxt hLA hLB hP hw hpre hU hJ
    obtain ⟨LU, hLU, hlen⟩ := exists_cast_head_kpJacquetLength_eq_one H hn hA c hc ψ D ε
      hcalc hrev hAt hdeg C hUC ω hgen hsc'
    refine ⟨Eq.ndrec (motive := fun s => 𝓡 s) LU hdeg, hhead LU hLU, ?_⟩
    rw [hlen, hjEq, show j = 0 by omega, Nat.choose_zero_right, Nat.cast_one]

end Langlands.KazhdanPatterson
