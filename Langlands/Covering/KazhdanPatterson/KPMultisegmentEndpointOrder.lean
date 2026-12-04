import Langlands.Covering.KazhdanPatterson.KPMultisegmentEnumeration
import Langlands.Covering.KazhdanPatterson.KPMultisegmentPrecedenceOrder
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order

/-! # Ordering genuine multisegments by the scalar norm of their last members

At a field unit of normalized absolute value less than one, the scalar by which the lift of
`a ^ n I` acts on the members of a cuspidal segment strictly decreases in norm along the
segment. The last member is therefore determined by the support, and sorting by its norm
gives permitted enumerations, endpoint groupings, and positionwise matched enumerations of
weakly equivalent multisegments. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Classical
open NormalizedTwoCocycle.Extension (inl projection)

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

/-- The singleton at the specified position on the same cuspidal line. -/
def KPCuspidalSegment.singletonAt (Δ : Seg) (i : ℕ) : Seg :=
  Δ.interval (Δ.val.start + (i : ℤ)) 1 Nat.one_pos

omit [NeZero n] in
/-- The only member of `Δ.singletonAt i` is the member of `Δ` at position `i`. -/
theorem KPCuspidalSegment.singletonAt_memberClass_zero (Δ : Seg) (i : ℕ) :
    (Δ.singletonAt i).memberClass 0 = Δ.memberClass i := by
  have h : ((Δ.val.start + (i : ℤ) : ℤ) : ℝ) + (0 : ℕ) = (Δ.val.start : ℝ) + (i : ℕ) := by
    simp
  simp only [memberClass, singletonAt, interval, KPSegment.member, h]
  rfl

/-- The scalar norm at the last member of the segment. -/
def segmentLastMemberNorm (a : Fˣ) (Δ : Seg) : ℝ :=
  ‖scalarPowerClassValue G D n a (Δ.memberClass (Δ.val.length - 1))‖

private abbrev CuspidalClass := Σ r : ℕ, letI := (D r).topology;
  SmoothRep.IsoClass.{0, u, u} ℂ (G r).Extension

private def scalarNormOnLine (a : Fˣ) (Δ : Seg) (t : ℝ) : ℝ :=
  ‖scalarPowerClassValue G D n a (KPCuspidalSegment.baseClass Δ)‖ *
    ((LocalField.residueNormalizedAbsoluteValue F (a : F)) ^ (n * Δ.val.rank)) ^
      (Δ.val.exponent * t)

private theorem memberScalarNorm_eq (a : Fˣ) (Δ : Seg) (i : ℕ) :
    ‖scalarPowerClassValue G D n a (Δ.memberClass i)‖ =
      scalarNormOnLine a Δ ((Δ.val.start : ℝ) + i) :=
  KPCuspidalSegment.norm_memberScalarValue a Δ i

private theorem scalarNormOnLine_strictAnti (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) (Δ : Seg) :
    StrictAnti (scalarNormOnLine a Δ) :=
  KPCuspidalSegment.scalarNorm_strictAnti a ha Δ

omit [NeZero n] in
/-- The last member of a segment lies in its support. -/
theorem KPCuspidalSegment.lastMemberClass_mem_support (Δ : Seg) :
    Δ.memberClass (Δ.val.length - 1) ∈ Δ.val.support :=
  ⟨⟨Δ.val.length - 1, Nat.sub_lt Δ.val.length_pos Nat.zero_lt_one⟩, rfl⟩

/-- The last member has the minimum scalar norm on the support. -/
theorem segmentLastMemberNorm_le_of_mem_support (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) (Δ : Seg)
    {z} (hz : z ∈ Δ.val.support) : segmentLastMemberNorm a Δ ≤ ‖scalarPowerClassValue G D n a z‖ := by
  obtain ⟨i, rfl⟩ := hz
  exact (Δ.memberScalarNorm_strictAnti a ha).antitone (by have := i.isLt; omega)

/-- Every member at the minimum norm is the last member as an isomorphism class. -/
theorem KPCuspidalSegment.eq_lastMemberClass_of_mem_support (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) (Δ : Seg)
    {z} (hz : z ∈ Δ.val.support)
    (he : ‖scalarPowerClassValue G D n a z‖ = segmentLastMemberNorm a Δ) :
    z = Δ.memberClass (Δ.val.length - 1) := by
  obtain ⟨i, rfl⟩ := hz
  exact congrArg Δ.memberClass ((Δ.memberScalarNorm_strictAnti a ha).injective he)

/-- The final scalar norm depends only on the support. -/
theorem segmentLastMemberNorm_eq_of_support_eq (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) {Δ Δ' : Seg}
    (h : Δ.val.support = Δ'.val.support) : segmentLastMemberNorm a Δ = segmentLastMemberNorm a Δ' := by
  apply le_antisymm
  · exact segmentLastMemberNorm_le_of_mem_support a ha Δ (h.ge Δ'.lastMemberClass_mem_support)
  · exact segmentLastMemberNorm_le_of_mem_support a ha Δ' (h.le Δ.lastMemberClass_mem_support)

/-- The final member as an isomorphism class is determined by the support. -/
theorem KPCuspidalSegment.lastMemberClass_eq_of_support_eq (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) {Δ Δ' : Seg}
    (h : Δ.val.support = Δ'.val.support) :
    Δ.memberClass (Δ.val.length - 1) = Δ'.memberClass (Δ'.val.length - 1) :=
  Δ'.eq_lastMemberClass_of_mem_support a ha (h.le Δ.lastMemberClass_mem_support)
    (segmentLastMemberNorm_eq_of_support_eq a ha h)

private theorem lastMemberNorm_lt_of_precedes (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) {Δ Δ' : Seg}
    (h : Δ.Precedes Δ') : segmentLastMemberNorm a Δ' < segmentLastMemberNorm a Δ := by
  obtain ⟨_, δ, k, ℓ, hℓ, hs, hs', _, hlt, _⟩ := h
  rw [← segmentLastMemberNorm_eq_of_support_eq a ha hs,
    ← segmentLastMemberNorm_eq_of_support_eq a ha hs', segmentLastMemberNorm,
    segmentLastMemberNorm, memberScalarNorm_eq, memberScalarNorm_eq]
  change scalarNormOnLine a δ ((k : ℝ) + ((ℓ - 1 : ℕ) : ℝ)) <
    scalarNormOnLine a δ ((δ.val.start : ℝ) + ((δ.val.length - 1 : ℕ) : ℝ))
  apply scalarNormOnLine_strictAnti a ha δ
  have hlast : δ.val.start + ((δ.val.length - 1 : ℕ) : ℤ) < k + ((ℓ - 1 : ℕ) : ℤ) := by
    have := δ.val.length_pos
    omega
  exact_mod_cast hlast

private theorem singletonAt_norm_eq_of_weakEquivalence
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {Δ Δ' : Seg} {i j : ℕ} (h : (Δ.singletonAt i).IsWeaklyEquivalent (Δ'.singletonAt j)) :
    ‖scalarPowerClassValue G D n a (Δ.memberClass i)‖ =
      ‖scalarPowerClassValue G D n a (Δ'.memberClass j)‖ := by
  have e := segmentScalarProduct_eq_of_weakEquivalence hExp a a ha h
  have single (T : Seg) (p : ℕ) :
      segmentScalarProduct a (T.singletonAt p) = scalarPowerClassValue G D n a (T.memberClass p) := by
    unfold segmentScalarProduct
    change (∏ k : Fin 1, scalarPowerClassValue G D n a ((T.singletonAt p).memberClass k)) = _
    rw [Fin.prod_univ_one]
    change scalarPowerClassValue G D n a ((T.singletonAt p).memberClass 0) = _
    rw [KPCuspidalSegment.singletonAt_memberClass_zero]
  rw [single, single] at e
  exact congrArg norm e

/-- Weakly equivalent segments give the same final scalar norm when the
reducibility exponent is determined by the weak class of the base. -/
theorem segmentLastMemberNorm_eq_of_weakEquivalence
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {Δ Δ' : Seg} (h : Δ.IsWeaklyEquivalent Δ') :
    segmentLastMemberNorm a Δ = segmentLastMemberNorm a Δ' := by
  obtain ⟨δ, δ', hr, hs, hs', ha', hl, hw⟩ := h
  rw [← segmentLastMemberNorm_eq_of_support_eq a ha hs,
    ← segmentLastMemberNorm_eq_of_support_eq a ha hs']
  apply singletonAt_norm_eq_of_weakEquivalence hExp a ha
  refine ⟨δ.singletonAt (δ.val.length - 1), δ'.singletonAt (δ'.val.length - 1),
    hr, rfl, rfl, ?_, rfl, hw⟩
  change δ.val.start + ((δ.val.length - 1 : ℕ) : ℤ) =
    δ'.val.start + ((δ'.val.length - 1 : ℕ) : ℤ)
  rw [ha', hl]

/-- Weak precedence strictly decreases the final scalar norm. -/
theorem segmentLastMemberNorm_lt_of_weaklyPrecedes
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {Δ Δ' : Seg} (h : Δ.WeaklyPrecedes Δ') :
    segmentLastMemberNorm a Δ' < segmentLastMemberNorm a Δ := by
  obtain ⟨δ, hweak, hprec⟩ := h
  exact (lastMemberNorm_lt_of_precedes a ha hprec).trans_eq
    (segmentLastMemberNorm_eq_of_weakEquivalence hExp a ha hweak).symm

/-- If the final norms are nondecreasing across a pair, an earlier endpoint
weakly equivalent to a member of the later segment can occur only at its endpoint. -/
theorem KPCuspidalSegment.pos_eq_last_of_endpoint_weakEquivalence
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {Δ Δ' : Seg} (hle : segmentLastMemberNorm a Δ ≤ segmentLastMemberNorm a Δ')
    (i : Fin Δ'.val.length)
    (h : (Δ.singletonAt (Δ.val.length - 1)).IsWeaklyEquivalent (Δ'.singletonAt i)) :
    (i : ℕ) = Δ'.val.length - 1 := by
  have he := singletonAt_norm_eq_of_weakEquivalence hExp a ha h
  have hi : (i : ℕ) ≤ Δ'.val.length - 1 := by have := i.isLt; omega
  apply le_antisymm hi
  by_contra! hlt
  have hnorm := Δ'.memberScalarNorm_strictAnti a ha hlt
  exact (not_lt_of_ge hle) (hnorm.trans_eq he.symm)

/-- Sorting by the final norm, with any compatible tie-break, gives a permitted enumeration. -/
theorem KPMultisegmentOrdering.isPrecedenceOrdered_of_monotone_lastMemberNorm
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (hs : Monotone (fun i => segmentLastMemberNorm a (d.segments i))) : d.IsPrecedenceOrdered := by
  intro i j hij hprec
  exact (not_lt_of_ge (hs hij.le)) (segmentLastMemberNorm_lt_of_weaklyPrecedes hExp a ha hprec)

/-- Sorting by the final norm and an endpoint class label groups equal weak endpoint
classes into contiguous blocks. No member in a later block is weakly equivalent to
the endpoint class of an earlier block. -/
theorem KPMultisegment.exists_endpointGrouped_of_labels
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    {β : Type*} (label : Seg → β)
    (hlabel : ∀ Δ Δ' : Seg, label Δ = label Δ' ↔
      (Δ.singletonAt (Δ.val.length - 1)).IsWeaklyEquivalent (Δ'.singletonAt (Δ'.val.length - 1)))
    (m : KPMultisegment.{u, u} hn hA K H c D ε) :
    ∃ d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε m.degree,
      d.multisegment = m ∧ d.IsPrecedenceOrdered ∧
      (∀ i j k : Fin d.length, i ≤ j → j ≤ k → label (d.segments i) = label (d.segments k) →
        label (d.segments i) = label (d.segments j)) ∧
      (∀ i j : Fin d.length, i < j → label (d.segments i) ≠ label (d.segments j) →
        ∀ t : Fin (d.segments j).val.length,
          ¬ ((d.segments i).singletonAt ((d.segments i).val.length - 1)).IsWeaklyEquivalent
            ((d.segments j).singletonAt t)) := by
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  let : LinearOrder β := linearOrderOfSTO WellOrderingRel
  let key : Seg → ℝ ×ₗ β := fun Δ => toLex (segmentLastMemberNorm a Δ, label Δ)
  let R : Seg → Seg → Prop := fun Δ Δ' => key Δ ≤ key Δ'
  let : Std.Total R := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans Seg R := ⟨fun _ _ _ => le_trans⟩
  let l := List.mergeSort m.toList (R · ·)
  have hm : (l : Multiset Seg) = m :=
    (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans (Multiset.coe_toList m)
  have hsorted : l.Pairwise R := List.pairwise_mergeSort' R m.toList
  let d₀ := KPMultisegmentOrdering.ofList l
  let d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε m.degree :=
    ⟨d₀.length, d₀.segments, d₀.degree_sum.trans (congrArg KPMultisegment.degree hm)⟩
  have hkey : Monotone (fun i : Fin d.length => key (d.segments i)) := by
    intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact hsorted.rel_get_of_lt h
    · exact le_rfl
  have hnorm : Monotone (fun i : Fin d.length => segmentLastMemberNorm a (d.segments i)) :=
    Prod.Lex.monotone_fst_ofLex.comp hkey
  refine ⟨d, (KPMultisegmentOrdering.multisegment_ofList l).trans hm,
    d.isPrecedenceOrdered_of_monotone_lastMemberNorm hExp a ha hnorm, ?_, ?_⟩
  · intro i j k hij hjk h
    have hends := singletonAt_norm_eq_of_weakEquivalence hExp a ha ((hlabel _ _).mp h)
    have hkeyEnds : key (d.segments i) = key (d.segments k) :=
      congrArg toLex (Prod.ext hends h)
    have hkeyMid := le_antisymm (hkey hij) ((hkey hjk).trans hkeyEnds.ge)
    exact congrArg (fun x : ℝ ×ₗ β => (ofLex x).2) hkeyMid
  · intro i j hij hne t h
    have ht := KPCuspidalSegment.pos_eq_last_of_endpoint_weakEquivalence hExp a ha
      (hnorm hij.le) t h
    exact hne ((hlabel _ _).mpr (by rwa [← ht]))

/-- Weakly equivalent multisegments have permitted enumerations in which the
segments match positionwise. The common sorting key is the final norm of the
matched pair. -/
theorem KPMultisegment.exists_matched_precedenceOrdered
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    {m m' : KPMultisegment.{u, u} hn hA K H c D ε} (h : m.IsWeaklyEquivalent m') :
    ∃ l l' : List Seg, (l : Multiset Seg) = m ∧ (l' : Multiset Seg) = m' ∧
      List.Forall₂ KPCuspidalSegment.IsWeaklyEquivalent l l' ∧
      (KPMultisegmentOrdering.ofList l).IsPrecedenceOrdered ∧
      (KPMultisegmentOrdering.ofList l').IsPrecedenceOrdered := by
  let Pair := {p : Seg × Seg // p.1.IsWeaklyEquivalent p.2}
  let left : Pair → Seg := fun p => p.val.1
  let right : Pair → Seg := fun p => p.val.2
  have pairings {m m' : Multiset Seg} (h : Multiset.Rel KPCuspidalSegment.IsWeaklyEquivalent m m') :
      ∃ l : List Pair, (l.map left : Multiset Seg) = m ∧ (l.map right : Multiset Seg) = m' := by
    induction h with
    | zero => exact ⟨[], rfl, rfl⟩
    | @cons Δ Δ' m m' hpair h ih =>
      obtain ⟨l, hl, hr⟩ := ih
      refine ⟨⟨(Δ, Δ'), hpair⟩ :: l, ?_, ?_⟩
      · change Δ ::ₘ (l.map left : Multiset Seg) = Δ ::ₘ m
        rw [hl]
      · change Δ' ::ₘ (l.map right : Multiset Seg) = Δ' ::ₘ m'
        rw [hr]
  obtain ⟨l, hl, hr⟩ := pairings h
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  let R : Pair → Pair → Prop := fun p q => segmentLastMemberNorm a (left p) ≤ segmentLastMemberNorm a (left q)
  let : Std.Total R := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans Pair R := ⟨fun _ _ _ => le_trans⟩
  let sorted := l.mergeSort (R · ·)
  have hp : sorted.Perm l := List.mergeSort_perm _ _
  have hs : sorted.Pairwise R := List.pairwise_mergeSort' R l
  have hnorm (p : Pair) : segmentLastMemberNorm a (left p) = segmentLastMemberNorm a (right p) :=
    segmentLastMemberNorm_eq_of_weakEquivalence hExp a ha p.property
  have hmatch (l : List Pair) :
      List.Forall₂ KPCuspidalSegment.IsWeaklyEquivalent (l.map left) (l.map right) := by
    induction l with
    | nil => exact .nil
    | cons p l ih => exact .cons p.property ih
  have ordered (f : Pair → Seg)
      (hf : ∀ p q, R p q → segmentLastMemberNorm a (f p) ≤ segmentLastMemberNorm a (f q)) :
      (KPMultisegmentOrdering.ofList (sorted.map f)).IsPrecedenceOrdered := by
    rw [KPMultisegmentOrdering.isPrecedenceOrdered_iff_pairwise]
    change (List.ofFn (sorted.map f).get).Pairwise _
    rw [List.ofFn_get, List.pairwise_map]
    exact hs.imp (fun {p q} hpq hprec =>
      (not_lt_of_ge (hf p q hpq)) (segmentLastMemberNorm_lt_of_weaklyPrecedes hExp a ha hprec))
  refine ⟨sorted.map left, sorted.map right, (Multiset.coe_eq_coe.mpr (hp.map left)).trans hl,
    (Multiset.coe_eq_coe.mpr (hp.map right)).trans hr, hmatch _, ordered left (fun _ _ h => h), ?_⟩
  apply ordered right
  intro p q hpq
  rw [← hnorm p, ← hnorm q]
  exact hpq

end Langlands.KazhdanPatterson
