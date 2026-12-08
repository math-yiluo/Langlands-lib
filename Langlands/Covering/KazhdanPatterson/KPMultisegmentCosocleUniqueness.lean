import Langlands.Covering.KazhdanPatterson.KPMixedRankMultisegmentHeadWords
import Langlands.Covering.KazhdanPatterson.KPMultisegmentSocleUniqueness
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductDuality
import Langlands.Covering.KazhdanPatterson.KPMultisegmentEndpointOrder
import Langlands.Covering.KazhdanPatterson.KPSegmentPrecedenceDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentContragredientProof

/-! # Uniqueness of Langlands multisegments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Combinatorics (eq_of_mutual_interleavings)

attribute [local instance] trivialCoefficientAction

universe u

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "Seg" => KPCuspidalSegment hn hA K H c D ε
local notation "DualSeg" => KPCuspidalSegment hn hA K H c D ε.inverse
local notation "Order" r => KPMultisegmentOrdering hn hA K H c D ε r
local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

private abbrev headClassOrder (a : Fˣ) : LinearOrder (KPWeakClass hn K H c D ε) :=
  letI := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
  inferInstanceAs (LinearOrder (OrderDual (KPWeakClass hn K H c D ε)))

namespace KPCuspidalSegment

private theorem weakWordDown_ne_nil (Δ : Seg) : Δ.weakWordDown ≠ [] :=
  fun h => Δ.val.length_pos.ne' (List.ofFn_eq_nil_iff.mp h)

private theorem weakWordDown_head (Δ : Seg) :
    Δ.weakWordDown.head Δ.weakWordDown_ne_nil = Δ.memberWeakClass (Δ.val.length - 1) := by
  simp only [weakWordDown, List.head_ofFn, Nat.sub_zero]

private theorem weakWordDown_pairwise_lt (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) (Δ : Seg) :
    letI := headClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
    Δ.weakWordDown.Pairwise (· < ·) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  have h : Δ.val.length - 1 - j.val < Δ.val.length - 1 - i.val := by
    have hij' : i.val < j.val := hij
    omega
  exact memberWeakClass_lt a ha Δ h

private theorem weakLabel_eq_of_weakWordDown_eq {Δ Ξ : Seg}
    (h : Δ.weakWordDown = Ξ.weakWordDown) : Δ.weakLabel = Ξ.weakLabel := by
  have hl : Δ.val.length = Ξ.val.length := by
    simpa only [weakWordDown, List.length_ofFn] using congrArg List.length h
  have hk : Δ.val.length - 1 < Δ.weakWordDown.length := by
    rw [weakWordDown, List.length_ofFn]
    exact Nat.sub_lt Δ.val.length_pos Nat.one_pos
  have he := List.getElem_of_eq h hk
  have hm : Δ.memberWeakClass 0 = Ξ.memberWeakClass 0 := by
    simpa only [weakWordDown, List.getElem_ofFn, Fin.val_cast, ← hl, Nat.sub_self] using he
  exact Prod.ext hl hm

private theorem dual_weakWordDown_lt_of_weaklyPrecedes
    (hunique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hExp : ∀ (Δ Ξ : DualSeg) (hr : Δ.val.rank = Ξ.val.rank),
      Δ.IsBaseWeaklyEquivalent Ξ hr → Δ.val.exponent = Ξ.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {Δ Ξ : Seg} (h : Δ.WeaklyPrecedes Ξ) :
    letI := headClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε.inverse) a
    Δ.contragredient.weakWordDown < Ξ.contragredient.weakWordDown := by
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  let := headClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε.inverse) a
  have hnorm := segmentLastMemberNorm_lt_of_weaklyPrecedes hExp a ha (h.contragredient hunique)
  have hlt : Δ.contragredient.memberWeakClass (Δ.contragredient.val.length - 1) <
      Ξ.contragredient.memberWeakClass (Ξ.contragredient.val.length - 1) := by
    change KPWeakClass.orderKey a _ < KPWeakClass.orderKey a _
    rw [KPWeakClass.orderKey, KPWeakClass.orderKey, Prod.Lex.toLex_lt_toLex]
    left
    rw [scalarNorm_memberWeakClass, scalarNorm_memberWeakClass]
    exact neg_lt_neg hnorm
  rw [← List.cons_head_tail Δ.contragredient.weakWordDown_ne_nil,
    ← List.cons_head_tail Ξ.contragredient.weakWordDown_ne_nil, weakWordDown_head, weakWordDown_head]
  exact List.Lex.rel hlt

end KPCuspidalSegment

namespace KPMultisegmentOrdering

/-- The head words of the smooth dual segments decrease lexicographically
when the weak-class order attached to `a` is reversed. -/
def IsDualHeadWordSorted (a : Fˣ) {r : ℕ} (d : Order r) : Prop :=
  letI := headClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε.inverse) a
  d.contragredient.headSegmentWords.Pairwise (· ≥ ·)

/-- Sorting the dual head words gives an allowed enumeration of the original
multisegment. -/
theorem exists_isDualHeadWordSorted
    (hunique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hExp : ∀ (Δ Ξ : DualSeg) (hr : Δ.val.rank = Ξ.val.rank),
      Δ.IsBaseWeaklyEquivalent Ξ hr → Δ.val.exponent = Ξ.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (d : Order r) :
    ∃ d' : Order r, d'.multisegment = d.multisegment ∧ d'.IsPrecedenceOrdered ∧
      d'.IsDualHeadWordSorted a := by
  let := headClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε.inverse) a
  let R : Seg → Seg → Prop := fun Δ Ξ => Ξ.contragredient.weakWordDown ≤ Δ.contragredient.weakWordDown
  let : Std.Total R := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans Seg R := ⟨fun _ _ _ h₁ h₂ => le_trans h₂ h₁⟩
  let l := (List.ofFn d.segments).mergeSort (R · ·)
  have hm : (l : KPMultisegment hn hA K H c D ε) = d.multisegment :=
    Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)
  have hsorted : l.Pairwise R := List.pairwise_mergeSort' R _
  have hsum : ∑ i : Fin l.length, (l.get i).val.degree = r := by
    rw [← d.multisegment_degree, ← hm]
    have h := congrArg List.sum (List.ofFn_getElem_eq_map l (fun Δ => Δ.val.degree))
    simpa only [KPMultisegment.degree, Multiset.map_coe, Multiset.sum_coe, List.sum_ofFn,
      List.get_eq_getElem] using h
  refine ⟨⟨l.length, l.get, hsum⟩, ?_, ?_, ?_⟩
  · change (List.ofFn l.get : KPMultisegment hn hA K H c D ε) = _
    rw [List.ofFn_get, hm]
  · intro i j hij hprec
    exact not_lt_of_ge (hsorted.rel_get_of_lt hij)
      (KPCuspidalSegment.dual_weakWordDown_lt_of_weaklyPrecedes hunique hExp a ha hprec)
  · change (List.ofFn fun i => (l.get i).contragredient.weakWordDown).Pairwise (· ≥ ·)
    exact List.pairwise_ofFn.mpr fun _ _ hij => hsorted.rel_get_of_lt hij

set_option maxHeartbeats 2500000 in
/-- If the products of heads for two sorted dual enumerations have a common
irreducible subrepresentation, their dual head word families coincide. -/
theorem dualHeadSegmentWords_eq_of_common_subrepresentation
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε.inverse)
    (hfac : KPTensorFactorsFor hn hA K H c D ε.inverse)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (G k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (hr : 0 < r) (d d' : Order r)
    (hs : d.IsDualHeadWordSorted a) (hs' : d'.IsDualHeadWordSorted a)
    (ω ω' : Subgroup.center (G r).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε.inverse)
    (hP : d.contragredient.IsCosocleProduct ω P)
    (hP' : d'.contragredient.IsCosocleProduct ω' P')
    (hcommon : P.HasCommonIrreducibleSubrepresentation P') :
    d.contragredient.headSegmentWords = d'.contragredient.headSegmentWords := by
  have h₁ := headSegmentWords_interleave_of_common_subrepresentation hrev hfac hskew hrad hdiag
    hmap hcochain hr d.contragredient d'.contragredient ω ω' P P' hP hP' hcommon
  have h₂ := headSegmentWords_interleave_of_common_subrepresentation hrev hfac hskew hrad hdiag
    hmap hcochain hr d'.contragredient d.contragredient ω' ω P' P hP' hP hcommon.symm
  let := headClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε.inverse) a
  have hne (e : Order r) : [] ∉ e.contragredient.headSegmentWords := by
    intro hv
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hv
    exact (e.contragredient.segments i).weakWordDown_ne_nil hi
  have hinc (e : Order r) : ∀ v ∈ e.contragredient.headSegmentWords, v.Pairwise (· < ·) := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (e.contragredient.segments i).weakWordDown_pairwise_lt a ha
  exact eq_of_mutual_interleavings hs hs' (hne d) (hne d') (hinc d) (hinc d') h₂ h₁

set_option maxHeartbeats 2500000 in
/-- Each dual head word determines the length and first ascending member class
of its dual segment. Reflecting dual weak equivalence recovers the original
multiset of weak labels. -/
theorem map_weakLabel_eq_of_dualHeadSegmentWords_eq
    (hExp : ∀ (Δ Ξ : Seg) (hr : Δ.val.rank = Ξ.val.rank),
      Δ.IsBaseWeaklyEquivalent Ξ hr → Δ.val.exponent = Ξ.val.exponent)
    (hExpDual : ∀ (Δ Ξ : DualSeg) (hr : Δ.val.rank = Ξ.val.rank),
      Δ.IsBaseWeaklyEquivalent Ξ hr → Δ.val.exponent = Ξ.val.exponent)
    (hunique : KPReducibilityExponentUnique hn hA K H c D ε.inverse)
    (hunique' : KPReducibilityExponentUnique hn hA K H c D ε.inverse.inverse)
    {r r' : ℕ} (d : Order r) (d' : Order r')
    (h : d.contragredient.headSegmentWords = d'.contragredient.headSegmentWords) :
    d.multisegment.map KPCuspidalSegment.weakLabel =
      d'.multisegment.map KPCuspidalSegment.weakLabel := by
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have hl : d.length = d'.length := by
    simpa only [headSegmentWords, List.length_ofFn, contragredient] using congrArg List.length h
  have hlist : List.ofFn (fun i => (d.segments i).weakLabel) =
      List.ofFn (fun i => (d'.segments i).weakLabel) := by
    apply List.ext_getElem (by simp only [List.length_ofFn, hl])
    intro k hk hk'
    rw [List.length_ofFn] at hk hk'
    have hw := List.getElem_of_eq h
      (by simpa only [headSegmentWords, List.length_ofFn, contragredient] using hk)
    let Δ := d.segments ⟨k, hk⟩
    let Ξ := d'.segments ⟨k, hk'⟩
    have hw' : Δ.contragredient.weakWordDown = Ξ.contragredient.weakWordDown := by
      simpa only [headSegmentWords, List.getElem_ofFn, contragredient, Δ, Ξ] using hw
    have he := KPCuspidalSegment.weakLabel_eq_of_weakWordDown_eq hw'
    have he' := (Δ.contragredient.weakLabel_eq_iff hExpDual Ξ.contragredient).mp he
    have hweak := KPCuspidalSegment.isWeaklyEquivalent_of_contragredient hunique hunique' he'
    simpa only [List.getElem_ofFn] using (Δ.weakLabel_eq_iff hExp Ξ).mpr hweak
  simp only [multisegment, Multiset.map_coe, List.map_ofFn, Function.comp_def, hlist]

end KPMultisegmentOrdering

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
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (Kₕ s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))
local notation "Order" r => KPMultisegmentOrdering hn hA Kₕ H c D ε r

set_option maxHeartbeats 3500000 in
include hH hψ in
/-- The dual of a Langlands head embeds irreducibly in the dual product
obtained from an allowed enumeration sorted by dual head words. -/
theorem KPMultisegmentOrdering.exists_dualHeadWordSorted_embedding_of_isLanglandsHead
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u}) (htwo : KPTwoSegmentProductStatement.{u})
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (hr : 0 < r) (d : Order r)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε) (hX : d.IsLanglandsHead ω X) :
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    ∃ d' : Order r, d'.multisegment = d.multisegment ∧ d'.IsPrecedenceOrdered ∧
      d'.IsDualHeadWordSorted a ∧
      ∃ P : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε.inverse,
        d'.contragredient.IsCosocleProduct ω⁻¹ P ∧ X.contragredient.obj.IsIrreducible ∧
          X.contragredient.obj.IsSubrepresentation P.obj := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (Gₕ r).Extension := (D r).isTopologicalGroup
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  have hExpDual := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε.inverse
  have hunique : KPReducibilityExponentUnique hn hA Kₕ H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  obtain ⟨hallowed, Q, hQ, hhead⟩ := hX
  obtain ⟨d', hm, hallowed', hsorted⟩ := d.exists_isDualHeadWordSorted hunique hExpDual a ha
  have hcompat : d.IsCompatible ω :=
    KPMultisegmentOrdering.IsCosocleProduct.isCompatible
      (kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ)
      (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
      (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hQ
  have hweak : d.multisegment.IsWeaklyEquivalent d'.multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr (by rw [hm])
  have hcompat' : d'.IsCompatible ω :=
    (KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily hζ H hH hn hA c hc
      ψ hψ D ε hr d d' hweak ω).mp hcompat
  obtain ⟨P, hP⟩ := KPMultisegmentOrdering.exists_cosocleProduct_hilbertFamily hζ H hH hn hA c hc
    ψ hψ D ε hS hr d' ω hcompat'
  have hsame : d.multisegment.SameSegments d'.multisegment := by
    unfold KPMultisegment.SameSegments
    rw [hm]
  obtain ⟨e⟩ := (KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements
    hζ H hH hn hA c hc ψ hψ D ε hassoc hone hcomm htwo d d' ω hallowed hallowed' hsame).2
      Q P hQ hP
  let e' := (ObjectProperty.ι _).mapIso e
  have hhead' := Classification.IsIrreducibleHead.of_equiv (SmoothRep.equivOfIso e') hhead
  have hseg (i : Fin d'.length) : KPSegmentContragredientFormulas hn hA Kₕ H c D ε
      (d'.segments i) :=
    kpSegmentContragredientStatement_of_socleHead hS F n hζ hn hA H hH c hc ψ hψ D ε
      (d'.segments i)
  obtain ⟨hPv, hPa⟩ := hP.contragredient_of_pos (d'.length_pos_of_degree_pos hr) hseg
  have hdual := hhead'.admissible_contragredient (kpCover_compactOpenCofinal (Gₕ r) (D r)) hPa
  obtain ⟨hi, j, hj, -⟩ := hdual
  exact ⟨d', hm, hallowed', hsorted, P.contragredient, hPv, hi, SmoothRep.ofHom j, hj⟩

set_option maxHeartbeats 3500000 in
include hH hψ in
/-- Isomorphic positive-rank Langlands heads in the Hilbert-pairing family
have weakly equivalent multisegments. -/
theorem kpLanglandsHeadDeterminesWeakClass_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u}) (htwo : KPTwoSegmentProductStatement.{u})
    {r : ℕ} (hr : 0 < r) :
    KPRealizationDeterminesWeakClass (fun d : Order r => d.IsLanglandsHead) := by
  intro d d' ω ω' X X' hX hX' he
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (Gₕ r).Extension := (D r).isTopologicalGroup
  obtain ⟨e⟩ := he
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  have hs := d.exists_dualHeadWordSorted_embedding_of_isLanglandsHead hζ H hH hn hA c hc
    ψ hψ D ε hS hassoc hone hcomm htwo a ha hr ω X hX
  have hs' := d'.exists_dualHeadWordSorted_embedding_of_isLanglandsHead hζ H hH hn hA c hc
    ψ hψ D ε hS hassoc hone hcomm htwo a ha hr ω' X' hX'
  obtain ⟨ds, hm, -, hs, P, hP, hπ, hXP⟩ := hs
  obtain ⟨ds', hm', -, hs', P', hP', -, j', hj'⟩ := hs'
  let e' := (ObjectProperty.ι _).mapIso e
  let ev := SmoothRep.contragredientIso e'.symm
  have hcommon : P.HasCommonIrreducibleSubrepresentation P' :=
    ⟨X.contragredient, hπ, hXP, ev.hom ≫ j', hj'.comp (SmoothRep.hom_hom_injective ev)⟩
  have hw := ds.dualHeadSegmentWords_eq_of_common_subrepresentation
    (kpHeadIsReversedSocle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε.inverse)
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε.inverse)
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)
    (fun s hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C)
    (fun _ _ _ _ => rfl) a ha hr ds' hs hs' ω⁻¹ ω'⁻¹ P P' hP hP' hcommon
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  have hExpDual := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε.inverse
  have hu : KPReducibilityExponentUnique hn hA Kₕ H c D ε.inverse :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε.inverse
  have huu : KPReducibilityExponentUnique hn hA Kₕ H c D ε.inverse.inverse :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε.inverse.inverse
  have hl := ds.map_weakLabel_eq_of_dualHeadSegmentWords_eq hExp hExpDual hu huu ds' hw
  rw [hm, hm'] at hl
  exact (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr hl

end HilbertFamily

end Langlands.KazhdanPatterson
