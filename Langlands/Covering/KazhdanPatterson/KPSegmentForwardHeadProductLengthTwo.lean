import Langlands.Covering.KazhdanPatterson.KPSegmentForwardHeadSocleUniformBound
import Langlands.Covering.KazhdanPatterson.KPSegmentForwardHeadUniformCount

/-! # Composition length of a forward product of preceding segment cosocles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Classification (IsIrreducibleSocle IsIrreducibleHead)
open Classification.SegmentSocleJacquetReduction

attribute [local instance] trivialCoefficientAction

universe u

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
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

variable (hn hA K H c D ε) in
omit [NeZero n] in
/-- The product of segment cosocles for a pair in precedence order has composition length two. -/
def KPForwardSegmentHeadProductLengthTwoFor : Prop :=
  ∀ {A B : Seg}, A.Precedes B →
    ∀ {ωA : Char A.val.degree} {ωB : Char B.val.degree}
      {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree},
      IsKPSegmentHead hn hA K H c D ε A.val ωA LA →
      IsKPSegmentHead hn hA K H c D ε B.val ωB LB →
      ∀ {N : ℕ} (h : A.val.degree + B.val.degree = N) {ω : Char N} {P : 𝓡 N},
        IsKPPairProduct (hn := hn) (hA := hA) A.val.degree_pos B.val.degree_pos h LA LB ω P →
        letI := (D N).topology; repLength P.obj.representation = 2

omit [NeZero n] in
set_option maxHeartbeats 850000 in
/-- For a product of two segment cosocles of the same cuspidal rank, an irreducible
socle and a proper irreducible head exhaust the composition factors when
their uniform Jacquet lengths exhaust the uniform Jacquet length of the product. -/
theorem IsKPPairProduct.repLength_eq_two_of_cosocles_uniformJacquet_bound
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    {A B : Seg} {r q : ℕ} (hq : 0 < q) (hAq : A.val.rank = q) (hBq : B.val.rank = q)
    {h : A.val.degree + B.val.degree = r} {C : BlockShape r} (hC : ∀ i, C.size i = q)
    {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree}
    {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {ω : Char r} {P S W : 𝓡 r}
    (hLA : IsKPSegmentHead hn hA K H c D ε A.val ωA LA)
    (hLB : IsKPSegmentHead hn hA K H c D ε B.val ωB LB)
    (hP : IsKPPairProduct (hn := hn) (hA := hA) A.val.degree_pos B.val.degree_pos h LA LB ω P)
    (hS : letI := (D r).topology; IsIrreducibleSocle P.obj.representation S.obj.representation)
    (hW : letI := (D r).topology; IsIrreducibleHead P.obj.representation W.obj.representation)
    (hfin : kpJacquetLength (𝒢 r) (D r) hn ε C P ≠ ⊤)
    (hproper : kpJacquetLength (𝒢 r) (D r) hn ε C W < kpJacquetLength (𝒢 r) (D r) hn ε C P)
    (hbound : kpJacquetLength (𝒢 r) (D r) hn ε C P ≤
      kpJacquetLength (𝒢 r) (D r) hn ε C S + kpJacquetLength (𝒢 r) (D r) hn ε C W) :
    letI := (D r).topology
    repLength P.obj.representation = 2 := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let d := KPMultisegmentOrdering.ofPair A B h
  let I := BlockShape.leviRootSubsetEquiv r (d.shape.flatten d.cuspidalRefinement)
  have hI : kpRootShape r I = d.shape.flatten d.cuspidalRefinement :=
    kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : I ⊆ BlockShape.leviRootSubsetEquiv r d.shape :=
    leviRootSubsetEquiv_flatten_subset d.shape d.cuspidalRefinement
  have hRank (i : Fin d.length) : (d.segments i).val.rank = q := by
    change Fin 2 at i
    fin_cases i
    · exact hAq
    · exact hBq
  have hirank : ∀ i : Fin (kpRootShape r I).length, (kpRootShape r I).size i = q := by
    rw [hI, d.flatten_cuspidalRefinement]
    intro i
    exact hRank (d.cuspidalIndex i).1
  have hIC := blockShape_eq_of_size_eq hq (kpRootShape r I) C hirank hC
  have hr : 0 < r := h ▸ Nat.add_pos_left A.val.degree_pos _
  let e := kpWholeLeviEquiv (𝒢 r) (D r)
  let V := fun Z : 𝓡 r => SmoothRep.pullback e Z.obj
  let J := kpLeviJacquet (𝒢 r) (D r) hn (Finset.subset_univ I)
  let m := fun k hk S => (hcalc.mapData k hk S).choose
  have hm : ∀ k (hk : 0 < k) S g, (m k hk S).cochain g = 1 :=
    fun k hk S => (hcalc.mapData k hk S).choose_spec
  obtain ⟨X, hX, f, hf⟩ := KPMultisegmentOrdering.exists_injective_kpLeviInduction_of_isCosocleProduct
    hrev hcalc.skew hcalc.radical hcalc.torus m hm hr d I hI hIJ
    (d.cuspidalShape_length_pos Nat.zero_lt_two) ω P
    (KPMultisegmentOrdering.ofPair_isCosocleProduct hLA hLB hP)
  have hRange : KPCuspidalInductionSubquotient (𝒢 r) (D r) hn (Finset.subset_univ I) (V P) :=
    ⟨_, isKPStandardCuspidal_of_shape _ _ hn I hI X.obj
      (kpMetaplecticTensor_quasicuspidal (hτ := hX) (hFactors := d.cuspidalFamilyDown_isKPQuasicuspidal)),
      SmoothRep.isSubquotient_iff_exists.mpr ⟨V P, f, 𝟙 _, hf, Function.surjective_id⟩⟩
  have hcomp (Z : 𝓡 r) : repLength ((J.obj (V Z)).representation) =
      kpJacquetLength (𝒢 r) (D r) hn ε C Z := by
    let E := kpShapeLeviEquiv (𝒢 r) (D r) I hIC
    exact (repLength_congr (SmoothRep.equivOfIso
      (kpNormalizedJacquetShapeIso (𝒢 r) (D r) hn ε I hIC Z).symm)).trans
      (repLength_comp_surjective _ E.toMonoidHom E.surjective)
  have hcomp₀ (Z : 𝓡 r) : repLength (V Z).representation = repLength Z.obj.representation :=
    repLength_comp_surjective _ e.toMonoidHom e.surjective
  have hPfin : (V P).HasFiniteLength := by
    apply (Derivative.hasFiniteLength_iff_repLength_ne_top _).mpr
    rw [hcomp₀]
    exact (Derivative.hasFiniteLength_iff_repLength_ne_top _).mp hP.hasFiniteLength
  have hS' : IsIrreducibleSocle (V P).representation (V S).representation :=
    hS.comp_groupMulEquiv e.toMulEquiv
  obtain ⟨hWi, p, hp, _⟩ := hW
  have hWi' : (V W).IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hWi
  let p' : V P ⟶ V W := (SmoothRep.pullbackFunctor e).map (SmoothRep.ofHom p)
  have hp' : Function.Surjective (SmoothRep.hom p') := hp
  rw [← hcomp₀]
  exact hS'.repLength_eq_two_of_exactFunctor_length_bound J
    (kpLeviJacquet_isExact (𝒢 r) (D r) hn (Finset.subset_univ I))
    hPfin hWi' p' hp' (hRange.uniformJacquet_nontrivial (𝒢 r) (D r) hn hq hirank)
    (by simpa only [hcomp] using hfin) (by simpa only [hcomp] using hproper)
    (by simpa only [hcomp] using hbound)

end General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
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
local notation "Pair" => IsKPPairProduct (hn := hn) (hA := hA)
  (K := K₀) (H := H) (c := c) (D := D) (ε := ε)

set_option maxHeartbeats 500000 in
/-- Transport the bound from a common-line presentation to the original preceding pair. -/
theorem KPForwardSegmentSocleUniformBoundAt.of_precedes
    (hBound : ∀ m, KPForwardSegmentSocleUniformBoundAt H hn hA c hc ψ D ε m)
    {A B : Seg} (hpre : A.Precedes B) {N : ℕ} (h : A.val.degree + B.val.degree = N)
    (C : BlockShape N) (hC : ∀ i, C.size i = A.val.rank)
    {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree}
    (hLA : IsKPSegmentHead hn hA K₀ H c D ε A.val ωA LA)
    (hLB : IsKPSegmentHead hn hA K₀ H c D ε B.val ωB LB)
    {ω : Char N} {P S : 𝓡 N}
    (hP : Pair A.val.degree_pos B.val.degree_pos h LA LB ω P)
    (hS : letI := (D N).topology; IsIrreducibleSocle P.obj.representation S.obj.representation) :
    ((((A.val.length + B.val.length).choose B.val.length -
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
  have h' : A'.val.degree + B'.val.degree = N := (congrArg₂ Nat.add dA dB).symm.trans h
  have hLA' := (A.constituents_of_support_eq A' hAr hAl hAeq ωA LA).2 hLA
  have hLB' := (B.constituents_of_support_eq B' hBr hBl hBeq ωB LB).2 hLB
  have hP' := IsKPInducedProduct.pair_transport A'.val.degree_pos B'.val.degree_pos h'
    dA dB (rfl : N = N) (rfl : N = N) hP
  have hC' (i : Fin C.length) : C.size i = E.val.rank := (hC i).trans hAr
  have hres := hBound (E.val.length + b) E E.val.length_pos hb hxy hend htouch rfl
    h' C hC' hLA' hLB' hP' hS
  have hjEq : A.overlapLength B = (E.val.start + (E.val.length : ℤ) - y).toNat := by
    change (A.val.support ∩ B.val.support).ncard = _
    rw [hAeq, hBeq]
    exact E.overlapLength_intervals E.val.length_pos hb hxy.le hend.le
  rw [hAl, hBl, hjEq]
  exact hres

set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complementary socle and head counts give composition length two for forward
products of preceding segment cosocles. -/
theorem kpForwardSegmentHeadProductLengthTwoFor
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hrev : KPHeadIsReversedSocle hn hA K₀ H c D ε)
    (hSocle : KPForwardSegmentHeadSocleFor hn hA K₀ H c D ε)
    (hBound : ∀ m, KPForwardSegmentSocleUniformBoundAt H hn hA c hc ψ D ε m)
    (hHead : KPForwardSegmentHeadUniformCountFor H hn hA c hc ψ D ε)
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K₀ H c D ε) :
    KPForwardSegmentHeadProductLengthTwoFor hn hA K₀ H c D ε := by
  intro A B hpre ωA ωB LA LB hLA hLB N h ω P hP
  subst N
  let N := A.val.degree + B.val.degree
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
          A.val.length * A.val.rank + B.val.length * B.val.rank
        rw [hrank, Nat.add_mul] }
  have hC (i : Fin C.length) : C.size i = A.val.rank := rfl
  have eS : ∃ S : 𝓡 N, IsIrreducibleSocle P.obj.representation S.obj.representation :=
    hSocle (A := A) (B := B) hpre hLA hLB rfl hP
  let S := eS.choose
  have hS : IsIrreducibleSocle P.obj.representation S.obj.representation := eS.choose_spec
  let w := (A.val.length + B.val.length).choose (A.overlapLength B)
  have eW : ∃ W : 𝓡 N, IsIrreducibleHead P.obj.representation W.obj.representation ∧
      kpJacquetLength (𝒢 N) (D N) hn ε C W = (w : ℕ∞) :=
    hHead (A := A) (B := B) hpre C hC hLA hLB hP
  let W := eW.choose
  have hW : IsIrreducibleHead P.obj.representation W.obj.representation := eW.choose_spec.1
  have hWlen : kpJacquetLength (𝒢 N) (D N) hn ε C W = (w : ℕ∞) := eW.choose_spec.2
  let p := (A.val.length + B.val.length).choose B.val.length
  have hSlen : ((p - w : ℕ) : ℕ∞) ≤ kpJacquetLength (𝒢 N) (D N) hn ε C S :=
    KPForwardSegmentSocleUniformBoundAt.of_precedes H hn hA c hc ψ D ε hBound hpre rfl
      C hC hLA hLB hP hS
  have hSymm : (A.val.length + B.val.length).choose A.val.length = p :=
    Nat.choose_symm_add (a := A.val.length) (b := B.val.length)
  have hPlen : kpJacquetLength (𝒢 N) (D N) hn ε C P = (p : ℕ∞) := by
    have hc := IsKPPairProduct.kpJacquetLength_eq_choose_of_segmentHeads hcalc hrev hLength
      A.val.rank_pos (A := A) (B := B) rfl hrank hC hLA hLB hP
    exact hc.trans (congrArg (fun k : ℕ => (k : ℕ∞)) hSymm)
  have hwp : w < p :=
    (choose_overlap_lt_pair hpre.overlapLength_lt.1 hpre.overlapLength_lt.2).trans_eq hSymm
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
  exact IsKPPairProduct.repLength_eq_two_of_cosocles_uniformJacquet_bound hcalc hrev A.val.rank_pos
    (A := A) (B := B) rfl hrank hC hLA hLB hP hS hW hfin hproper htotal

end Langlands.KazhdanPatterson
