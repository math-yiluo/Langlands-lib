import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.KPMultisegment
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

/-! # Ordering genuine multisegments by the scalar norm of their first members -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Classical
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "G" => (fun r : ℕ => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c))

private abbrev Segment := KPCuspidalSegment.{u, u} hn hA K H c D ε
local notation "Seg" => (Segment (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε))

private abbrev CuspidalClass := Σ r : ℕ, letI := (D r).topology;
  SmoothRep.IsoClass.{0, u, u} ℂ (G r).Extension

/-- The class of a segment member, indexed by the rank of its cover. -/
def KPCuspidalSegment.memberClass (Δ : Seg) (i : ℕ) :
    CuspidalClass (K := K) (H := H) (c := c) (D := D) :=
  letI : TopologicalSpace (G Δ.val.rank).Extension := (D Δ.val.rank).topology
  ⟨Δ.val.rank, (Δ.val.member i).obj.isoClass⟩

open KPCuspidalSegment

def KPCuspidalSegment.baseClass (Δ : Seg) : CuspidalClass (K := K) (H := H) (c := c) (D := D) :=
  letI : TopologicalSpace (G Δ.val.rank).Extension := (D Δ.val.rank).topology
  ⟨Δ.val.rank, Δ.val.base.obj.isoClass⟩

/-- The norm of the scalar action of the lift of `a ^ n I` on the first member of a segment. -/
def segmentFirstMemberNorm (a : Fˣ) (Δ : Seg) : ℝ :=
  ‖scalarPowerClassValue G D n a (memberClass Δ 0)‖

private theorem memberScalarValue (a : Fˣ) (Δ : Seg) (i : ℕ) :
    scalarPowerClassValue G D n a (memberClass Δ i) =
      ((((LocalField.residueNormalizedAbsoluteValue F (a : F)) ^ (n * Δ.val.rank)) ^
        (Δ.val.exponent * ((Δ.val.start : ℝ) + i)) : ℝ) : ℂ) *
          scalarPowerClassValue G D n a (baseClass Δ) := by
  let : TopologicalSpace (G Δ.val.rank).Extension := (D Δ.val.rank).topology
  exact scalarPowerClassValue_realTwist G D n hA ε a _ Δ.val.base Δ.property.1.1

theorem KPCuspidalSegment.norm_memberScalarValue (a : Fˣ) (Δ : Seg) (i : ℕ) :
    ‖scalarPowerClassValue G D n a (memberClass Δ i)‖ =
      ‖scalarPowerClassValue G D n a (baseClass Δ)‖ *
        ((LocalField.residueNormalizedAbsoluteValue F (a : F)) ^ (n * Δ.val.rank)) ^
          (Δ.val.exponent * ((Δ.val.start : ℝ) + i)) := by
  rw [memberScalarValue, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (pow_nonneg (AbsoluteValue.nonneg _ _) _) _), mul_comm]

private theorem baseScalarNorm_pos (a : Fˣ) (Δ : Seg) :
    0 < ‖scalarPowerClassValue G D n a (baseClass Δ)‖ := by
  let : TopologicalSpace (G Δ.val.rank).Extension := (D Δ.val.rank).topology
  apply norm_pos_iff.mpr
  exact (scalarPowerClassValue_acts G D n hA Δ.val.rank a Δ.val.base.obj Δ.property.1.1).1

theorem KPCuspidalSegment.scalarNorm_strictAnti (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) (Δ : Seg) :
    StrictAnti (fun t : ℝ => ‖scalarPowerClassValue G D n a (baseClass Δ)‖ *
      ((LocalField.residueNormalizedAbsoluteValue F (a : F)) ^ (n * Δ.val.rank)) ^
        (Δ.val.exponent * t)) := by
  have ha0 : 0 < LocalField.residueNormalizedAbsoluteValue F (a : F) :=
    (LocalField.residueNormalizedAbsoluteValue F).pos_iff.mpr a.ne_zero
  intro x y hxy
  apply mul_lt_mul_of_pos_left _ (baseScalarNorm_pos a Δ)
  exact Real.rpow_lt_rpow_of_exponent_gt (pow_pos ha0 _)
    (pow_lt_one₀ ha0.le ha (Nat.mul_ne_zero (NeZero.ne n) Δ.val.rank_pos.ne'))
    (mul_lt_mul_of_pos_left hxy Δ.property.2.1)

theorem KPCuspidalSegment.memberScalarNorm_strictAnti (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) (Δ : Seg) :
    StrictAnti (fun i : ℕ => ‖scalarPowerClassValue G D n a (memberClass Δ i)‖) := by
  intro i j hij
  change ‖scalarPowerClassValue G D n a (memberClass Δ j)‖ <
    ‖scalarPowerClassValue G D n a (memberClass Δ i)‖
  rw [norm_memberScalarValue a Δ j, norm_memberScalarValue a Δ i]
  have h : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  exact scalarNorm_strictAnti a ha Δ (add_lt_add_right h _)

/-- Distinct positions of a cuspidal segment give distinct representation classes. -/
theorem KPCuspidalSegment.memberClass_injective (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) (Δ : Seg) :
    Function.Injective (memberClass Δ) := by
  intro i j h
  apply (memberScalarNorm_strictAnti a ha Δ).injective
  exact congrArg (fun z => ‖scalarPowerClassValue G D n a z‖) h

/-- The class on the cuspidal line at a given integer index, measured from
the base of the segment. -/
def KPCuspidalSegment.classAt (Δ : Seg) (i : ℤ) :
    CuspidalClass (K := K) (H := H) (c := c) (D := D) :=
  memberClass (Δ.interval i 1 Nat.one_pos) 0

/-- Every integer index on the cuspidal line gives a different class. -/
theorem KPCuspidalSegment.classAt_injective (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) (Δ : Seg) :
    Function.Injective Δ.classAt := by
  have hm : StrictAnti fun i : ℤ => ‖scalarPowerClassValue G D n a (Δ.classAt i)‖ := by
    intro i j hij
    change ‖scalarPowerClassValue G D n a ((Δ.interval j 1 Nat.one_pos).memberClass 0)‖ <
      ‖scalarPowerClassValue G D n a ((Δ.interval i 1 Nat.one_pos).memberClass 0)‖
    rw [norm_memberScalarValue a (Δ.interval j 1 Nat.one_pos) 0,
      norm_memberScalarValue a (Δ.interval i 1 Nat.one_pos) 0]
    simp only [Nat.cast_zero, add_zero]
    exact scalarNorm_strictAnti a ha Δ (show (i : ℝ) < (j : ℝ) by exact_mod_cast hij)
  intro i j h
  exact hm.injective (congrArg (fun x => ‖scalarPowerClassValue G D n a x‖) h)

/-- The first scalar norm is determined by the support of the segment. -/
theorem segmentFirstMemberNorm_eq_of_support_eq (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) {Δ Δ' : Seg}
    (h : Δ.val.support = Δ'.val.support) :
    segmentFirstMemberNorm a Δ = segmentFirstMemberNorm a Δ' := by
  have aux {S T : Seg} (hST : S.val.support ⊆ T.val.support) :
      segmentFirstMemberNorm a S ≤ segmentFirstMemberNorm a T := by
    have hS : memberClass S 0 ∈ S.val.support := ⟨⟨0, S.val.length_pos⟩, rfl⟩
    obtain ⟨i, hi⟩ := hST hS
    change memberClass T i = memberClass S 0 at hi
    unfold segmentFirstMemberNorm
    rw [← hi]
    exact (memberScalarNorm_strictAnti a ha T).antitone (Nat.zero_le _)
  exact le_antisymm (aux h.le) (aux h.ge)

private theorem segmentFirstMemberNorm_lt_of_precedes (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) {Δ Δ' : Seg}
    (h : KPCuspidalSegment.Precedes Δ Δ') :
    segmentFirstMemberNorm a Δ' < segmentFirstMemberNorm a Δ := by
  obtain ⟨_, δ, k, ℓ, hℓ, hs, hs', hlt, _, _⟩ := h
  rw [← segmentFirstMemberNorm_eq_of_support_eq a ha hs,
    ← segmentFirstMemberNorm_eq_of_support_eq a ha hs']
  unfold segmentFirstMemberNorm
  rw [norm_memberScalarValue, norm_memberScalarValue]
  change ‖scalarPowerClassValue G D n a (baseClass δ)‖ *
      ((LocalField.residueNormalizedAbsoluteValue F (a : F)) ^ (n * δ.val.rank)) ^
        (δ.val.exponent * ((k : ℝ) + (0 : ℕ))) < _
  have hlt' : (δ.val.start : ℝ) < (k : ℝ) := by exact_mod_cast hlt
  simpa only [Nat.cast_zero, add_zero] using scalarNorm_strictAnti a ha δ hlt'

/-- The cuspidal bases are weakly equivalent after identifying their ranks. -/
def KPCuspidalSegment.IsBaseWeaklyEquivalent (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank) : Prop :=
  letI : TopologicalSpace (G Δ'.val.rank).Extension := (D Δ'.val.rank).topology
  IsKPWeaklyEquivalent (inl (G Δ'.val.rank)) (projection (G Δ'.val.rank))
    (D Δ'.val.rank).continuous_projection (projection_inl (G Δ'.val.rank)) n hn ε
    (Eq.ndrec (motive := fun r => letI := (D r).topology;
      GenuineSmoothRep.{u, u, u} (inl (G r)) ε) Δ.val.base hr) Δ'.val.base

private theorem baseScalarValue_eq_of_weakBases (a : Fˣ) (Δ Δ' : Seg)
    (hr : Δ.val.rank = Δ'.val.rank) (hw : Δ.IsBaseWeaklyEquivalent Δ' hr) :
    scalarPowerClassValue G D n a (baseClass Δ) =
      scalarPowerClassValue G D n a (baseClass Δ') := by
  have aux (r s : ℕ) (h : r = s)
      (V : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
      (W : KPGenuineSmoothRep.{u, u} (G s) (D s).topology ε)
      (hV : letI := (D r).topology; V.obj.IsIrreducible)
      (hVW : letI := (D s).topology;
        IsKPWeaklyEquivalent (inl (G s)) (projection (G s)) (D s).continuous_projection
          (projection_inl (G s)) n hn ε
          (Eq.ndrec (motive := fun t => KPGenuineSmoothRep.{u, u} (G t) (D t).topology ε) V h) W) :
      scalarPowerClassValue G D n a ⟨r, letI := (D r).topology; V.obj.isoClass⟩ =
        scalarPowerClassValue G D n a ⟨s, letI := (D s).topology; W.obj.isoClass⟩ := by
    subst s
    exact scalarPowerClassValue_eq_of_weakEquivalence G D n hA ε hn a V W hV hVW
  exact aux _ _ hr Δ.val.base Δ'.val.base Δ.property.1.1 hw

private theorem memberScalarValue_eq_of_weakBases (a : Fˣ) (Δ Δ' : Seg)
    (hr : Δ.val.rank = Δ'.val.rank) (hw : Δ.IsBaseWeaklyEquivalent Δ' hr)
    (he : Δ.val.exponent = Δ'.val.exponent) (hs : Δ.val.start = Δ'.val.start) (i : ℕ) :
    scalarPowerClassValue G D n a (memberClass Δ i) =
      scalarPowerClassValue G D n a (memberClass Δ' i) := by
  simp only [memberScalarValue, baseScalarValue_eq_of_weakBases a Δ Δ' hr hw, he, hs, hr]

private theorem firstNorm_eq_of_weakEquivalence
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) {Δ Δ' : Seg}
    (h : KPCuspidalSegment.IsWeaklyEquivalent Δ Δ') :
    segmentFirstMemberNorm a Δ = segmentFirstMemberNorm a Δ' := by
  obtain ⟨δ, δ', hr, hs, hs', hstart, _, hw⟩ := h
  rw [← segmentFirstMemberNorm_eq_of_support_eq a ha hs,
    ← segmentFirstMemberNorm_eq_of_support_eq a ha hs']
  unfold segmentFirstMemberNorm
  rw [memberScalarValue_eq_of_weakBases a δ δ' hr hw (hExp δ δ' hr hw) hstart]

/-- Weak precedence strictly decreases the norm of the scalar action on the
first member, once the reducibility exponent is invariant under weak
equivalence of the base. -/
theorem segmentFirstMemberNorm_lt_of_weaklyPrecedes
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {Δ Δ' : Seg} (h : Δ.WeaklyPrecedes Δ') :
    segmentFirstMemberNorm a Δ' < segmentFirstMemberNorm a Δ := by
  obtain ⟨δ, heq, hδ⟩ := h
  exact (segmentFirstMemberNorm_lt_of_precedes a ha hδ).trans_eq
    (firstNorm_eq_of_weakEquivalence hExp a ha heq).symm

/-- The product of the small-centre scalar values on the original cuspidal members. -/
def segmentScalarProduct (a : Fˣ) (Δ : Seg) : ℂ :=
  ∏ i : Fin Δ.val.length, scalarPowerClassValue G D n a (memberClass Δ i)

private theorem memberMultiset_eq_of_support_eq (b : Fˣ)
    (hb : LocalField.residueNormalizedAbsoluteValue F (b : F) < 1) {Δ Δ' : Seg}
    (h : Δ.val.support = Δ'.val.support) :
    ((List.ofFn (fun i : Fin Δ.val.length => memberClass Δ i)) :
      Multiset (CuspidalClass (K := K) (H := H) (c := c) (D := D))) =
      ↑(List.ofFn (fun i : Fin Δ'.val.length => memberClass Δ' i)) := by
  have nodup (δ : Seg) : (List.ofFn (fun i : Fin δ.val.length => memberClass δ i)).Nodup :=
    List.nodup_ofFn_ofInjective ((δ.memberClass_injective b hb).comp Fin.val_injective)
  apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (nodup Δ))
    (Multiset.coe_nodup.mpr (nodup Δ'))).mpr
  intro v
  simp only [Multiset.mem_coe, List.mem_ofFn']
  change v ∈ Δ.val.support ↔ v ∈ Δ'.val.support
  rw [h]

/-- The product of the scalar values depends on the segment's support. -/
theorem segmentScalarProduct_eq_of_support_eq (a b : Fˣ)
    (hb : LocalField.residueNormalizedAbsoluteValue F (b : F) < 1) {Δ Δ' : Seg}
    (h : Δ.val.support = Δ'.val.support) :
    segmentScalarProduct a Δ = segmentScalarProduct a Δ' := by
  have heq := congrArg (fun m => (m.map (scalarPowerClassValue G D n a)).prod)
    (memberMultiset_eq_of_support_eq b hb h)
  simpa only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn,
    Function.comp_def, segmentScalarProduct] using heq

/-- The scalar products agree for weakly equivalent segments once the
reducibility exponent is invariant under weak equivalence of the base. -/
theorem segmentScalarProduct_eq_of_weakEquivalence
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a b : Fˣ) (hb : LocalField.residueNormalizedAbsoluteValue F (b : F) < 1) {Δ Δ' : Seg}
    (h : KPCuspidalSegment.IsWeaklyEquivalent Δ Δ') :
    segmentScalarProduct a Δ = segmentScalarProduct a Δ' := by
  obtain ⟨δ, δ', hr, hs, hs', hstart, hlength, hw⟩ := h
  rw [← segmentScalarProduct_eq_of_support_eq a b hb hs, ← segmentScalarProduct_eq_of_support_eq a b hb hs']
  unfold segmentScalarProduct
  refine Fintype.prod_equiv (finCongr hlength) _ _ ?_
  intro i
  exact memberScalarValue_eq_of_weakBases a δ δ' hr hw (hExp δ δ' hr hw) hstart i

/-- The product of the cuspidal small-centre scalars of all the segments. -/
def KPMultisegment.scalarProduct (m : KPMultisegment.{u, u} hn hA K H c D ε) (a : Fˣ) : ℂ :=
  (m.map (segmentScalarProduct a)).prod

/-- Matching the weak equivalence classes of the segments preserves the small-centre scalar product. -/
theorem KPMultisegment.scalarProduct_eq_of_weakEquivalence
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a b : Fˣ) (hb : LocalField.residueNormalizedAbsoluteValue F (b : F) < 1)
    {m m' : KPMultisegment.{u, u} hn hA K H c D ε} (h : m.IsWeaklyEquivalent m') :
    m.scalarProduct a = m'.scalarProduct a := by
  have hm : m.map (segmentScalarProduct a) = m'.map (segmentScalarProduct a) :=
    Multiset.rel_eq.mp (Multiset.rel_map.mpr
      (Multiset.Rel.mono h (fun _ _ _ _ hseg => segmentScalarProduct_eq_of_weakEquivalence hExp a b hb hseg)))
  exact congrArg Multiset.prod hm

/-- A nonpreceding enumeration follows from invariance of the reducibility exponent
under weak equivalence of the cuspidal base. -/
theorem KPMultisegment.exists_precedenceOrdered_of_exponent_invariant
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (m : KPMultisegment.{u, u} hn hA K H c D ε) :
    ∃ d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε m.degree,
      d.multisegment = m ∧ d.IsPrecedenceOrdered := by
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  let R : Seg → Seg → Prop := fun Δ Δ' => segmentFirstMemberNorm a Δ ≤ segmentFirstMemberNorm a Δ'
  let : Std.Total R := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans Seg R := ⟨fun _ _ _ => le_trans⟩
  let l := List.mergeSort m.toList (R · ·)
  have hm : (l : Multiset Seg) = m :=
    (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans (Multiset.coe_toList m)
  have hsorted : l.Pairwise R := List.pairwise_mergeSort' R m.toList
  have hsum : ∑ i : Fin l.length, (l.get i).val.degree = m.degree := by
    rw [← hm]
    have h := congrArg List.sum (List.ofFn_getElem_eq_map l (fun Δ => Δ.val.degree))
    simpa only [KPMultisegment.degree, Multiset.map_coe, Multiset.sum_coe, List.sum_ofFn,
      List.get_eq_getElem] using h
  let d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε m.degree := ⟨l.length, l.get, hsum⟩
  refine ⟨d, ?_, ?_⟩
  · change (List.ofFn l.get : Multiset Seg) = m
    rw [List.ofFn_get, hm]
  · intro i j hij hprec
    have hle : segmentFirstMemberNorm a (d.segments i) ≤ segmentFirstMemberNorm a (d.segments j) :=
      hsorted.rel_get_of_lt hij
    exact (not_lt_of_ge hle) (segmentFirstMemberNorm_lt_of_weaklyPrecedes hExp a ha hprec)

end Langlands.KazhdanPatterson
