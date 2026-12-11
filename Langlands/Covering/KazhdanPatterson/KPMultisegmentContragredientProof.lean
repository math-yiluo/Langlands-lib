import Langlands.Covering.KazhdanPatterson.KPMultisegmentMapWords
import Langlands.Covering.KazhdanPatterson.KPWeakClassContragredient
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualAssembly
import Langlands.Covering.KazhdanPatterson.KPMultisegmentClassificationProof
import Langlands.Combinatorics.WordInterleavingImages

/-! # Contragredients of Zelevinsky and Langlands constituents -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Combinatorics (IsWordInterleaving eq_of_mutual_interleavings)
open Langlands.Classification (HasScalarCharacter IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

/-- Concatenating the reversed images of a list of words is the reversed image of
the concatenation of the words in reverse order. -/
private theorem flatten_map_reverse_map {α β : Type*} (g : α → β) (l : List (List α)) :
    (l.map fun w => (w.map g).reverse).flatten = ((l.reverse.flatten).map g).reverse := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.map_cons, List.flatten_cons, ih, List.reverse_cons, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.reverse_append]

/-- A surjection onto a nontrivial representation followed by an injection is a nonzero
morphism of smooth representations. -/
private theorem ofHom_comp_ne_zero {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {X Y Z : SmoothRep.{0, _, u} ℂ Γ} (hY : Y.representation.IsIrreducible)
    (q : X.representation.IntertwiningMap Y.representation) (hq : Function.Surjective q)
    (j : Y.representation.IntertwiningMap Z.representation) (hj : Function.Injective j) :
    SmoothRep.ofHom (j.comp q) ≠ 0 := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hY
  have : Nontrivial Y := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Γ) Y.representation.asModule
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : Y)
  obtain ⟨w, rfl⟩ := hq v
  have h0 : j (q w) = 0 := congrArg (fun φ => SmoothRep.hom φ w) h
  exact hv (hj (h0.trans (map_zero j).symm))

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

/-- The order on weak classes opposite to the one attached to `a`; the decreasing words of
segments increase for it. -/
private abbrev oppositeClassOrder (a : Fˣ) : LinearOrder (KPWeakClass hn K H c D ε) :=
  letI := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
  inferInstanceAs (LinearOrder (OrderDual (KPWeakClass hn K H c D ε)))

namespace KPCuspidalSegment

private theorem weakWordDown_ne_nil' (Δ : Seg) : Δ.weakWordDown ≠ [] :=
  fun h => Δ.val.length_pos.ne' (List.ofFn_eq_nil_iff.mp h)

private theorem weakWordDown_head' (Δ : Seg) :
    Δ.weakWordDown.head Δ.weakWordDown_ne_nil' = Δ.memberWeakClass (Δ.val.length - 1) := by
  simp only [weakWordDown, List.head_ofFn, Nat.sub_zero]

private theorem weakWordDown_pairwise_lt' (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) (Δ : Seg) :
    letI := oppositeClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
    Δ.weakWordDown.Pairwise (· < ·) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  have h : Δ.val.length - 1 - j.val < Δ.val.length - 1 - i.val := by
    have hij' : i.val < j.val := hij
    omega
  exact memberWeakClass_lt a ha Δ h

/-- If `Δ` weakly precedes `Ξ`, the decreasing word of `Ξ` is smaller than that of `Δ`
for the opposite order of weak classes. -/
private theorem weakWordDown_lt_of_weaklyPrecedes
    (hExp : ∀ (Δ Ξ : Seg) (hr : Δ.val.rank = Ξ.val.rank),
      Δ.IsBaseWeaklyEquivalent Ξ hr → Δ.val.exponent = Ξ.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {Δ Ξ : Seg} (h : Δ.WeaklyPrecedes Ξ) :
    letI := oppositeClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
    Ξ.weakWordDown < Δ.weakWordDown := by
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  let := oppositeClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
  have hnorm := segmentLastMemberNorm_lt_of_weaklyPrecedes hExp a ha h
  have hlt : Ξ.memberWeakClass (Ξ.val.length - 1) < Δ.memberWeakClass (Δ.val.length - 1) := by
    change KPWeakClass.orderKey a _ < KPWeakClass.orderKey a _
    rw [KPWeakClass.orderKey, KPWeakClass.orderKey, Prod.Lex.toLex_lt_toLex]
    left
    rw [scalarNorm_memberWeakClass, scalarNorm_memberWeakClass]
    exact neg_lt_neg hnorm
  rw [← List.cons_head_tail Ξ.weakWordDown_ne_nil', ← List.cons_head_tail Δ.weakWordDown_ne_nil',
    weakWordDown_head', weakWordDown_head']
  exact List.Lex.rel hlt

end KPCuspidalSegment

namespace KPMultisegmentOrdering

/-- Some permitted enumeration `d'` of the multisegment of `d` has lexicographically
nondecreasing pointwise-dual segment words. Hence the reversed dual enumeration
`d'.contragredientReverse` has lexicographically nonincreasing segment words, which is
`IsWordSorted`. -/
theorem exists_isWordSorted_contragredientReverse
    (hunique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hExpDual : ∀ (Δ Ξ : DualSeg) (hr : Δ.val.rank = Ξ.val.rank),
      Δ.IsBaseWeaklyEquivalent Ξ hr → Δ.val.exponent = Ξ.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (d : Order r) :
    ∃ d' : Order r, d'.multisegment = d.multisegment ∧ d'.IsPrecedenceOrdered ∧
      d'.contragredientReverse.IsWordSorted a := by
  let := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D)
    (ε := ε.inverse) a
  let R : Seg → Seg → Prop := fun Δ Ξ => Δ.contragredient.weakWord ≤ Ξ.contragredient.weakWord
  let : Std.Total R := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans Seg R := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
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
      (KPCuspidalSegment.weakWord_lt_of_weaklyPrecedes hExpDual a ha (hprec.contragredient hunique))
  · unfold IsWordSorted
    rw [segmentWords_contragredientReverse]
    apply List.pairwise_reverse.mpr
    change (List.ofFn fun i => (l.get i).contragredient.weakWord).Pairwise (fun x y => y ≥ x)
    exact List.pairwise_ofFn.mpr fun _ _ hij => hsorted.rel_get_of_lt hij

/-- Some allowed enumeration of a multisegment has decreasing words increasing
lexicographically for the order of weak classes opposite to the one attached to `a`. -/
private theorem exists_headWordAscending
    (hExp : ∀ (Δ Ξ : Seg) (hr : Δ.val.rank = Ξ.val.rank),
      Δ.IsBaseWeaklyEquivalent Ξ hr → Δ.val.exponent = Ξ.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (d : Order r) :
    ∃ d' : Order r, d'.multisegment = d.multisegment ∧ d'.IsPrecedenceOrdered ∧
      (letI := oppositeClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
       d'.headSegmentWords.Pairwise (· ≤ ·)) := by
  let := oppositeClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
  let R : Seg → Seg → Prop := fun Δ Ξ => Δ.weakWordDown ≤ Ξ.weakWordDown
  let : Std.Total R := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans Seg R := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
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
      (KPCuspidalSegment.weakWordDown_lt_of_weaklyPrecedes hExp a ha hprec)
  · change (List.ofFn fun i => (l.get i).weakWordDown).Pairwise (· ≤ ·)
    exact List.pairwise_ofFn.mpr fun _ _ hij => hsorted.rel_get_of_lt hij

variable (hfac : KPTensorFactorsFor hn hA K H c D ε.inverse)
  (hfac' : KPTensorFactorsFor hn hA K H c D ε.inverse.inverse)
  (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
  (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
  (hdiag : ∀ k (t v : Fin k → Fˣ),
    ((K k).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c))
      (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
  (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)

set_option maxHeartbeats 4000000 in
include hfac hfac' hskew hrad hdiag hmap hcochain in
/-- **Contragredient of a Zelevinsky constituent.** Let `d` be an allowed enumeration whose
dual enumeration in reverse order is sorted by segment words. Then the contragredient of
the Zelevinsky constituent of `d` at `ω` is the Zelevinsky constituent of the reversed
dual enumeration at `ω⁻¹`. -/
theorem IsZelevinskySocle.contragredientReverse_of_isWordSorted
    (hclass : ∀ r, KPMultisegmentClassificationAtRank hn hA K H c D ε.inverse r)
    (hsegment : ∀ Δ : Seg, KPSegmentContragredientFormulas hn hA K H c D ε Δ)
    (hsegment' : ∀ Δ : DualSeg, KPSegmentContragredientFormulas hn hA K H c D ε.inverse Δ)
    (hunique' : KPReducibilityExponentUnique hn hA K H c D ε.inverse)
    (hExpDual : ∀ (Δ Ξ : DualSeg) (hr : Δ.val.rank = Ξ.val.rank),
      Δ.IsBaseWeaklyEquivalent Ξ hr → Δ.val.exponent = Ξ.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (hr : 0 < r) {d : Order r} (hs : d.contragredientReverse.IsWordSorted a)
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε} (hZ : d.IsZelevinskySocle ω Z) :
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    d.contragredientReverse.IsZelevinskySocle ω⁻¹ Z.contragredient := by
  let _ : TopologicalSpace (G r).Extension := (D r).topology
  let _ : IsTopologicalGroup (G r).Extension := (D r).isTopologicalGroup
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  let hG := kpCover_compactOpenCofinal (G r) (D r)
  have hcl := hclass r
  let dv := d.contragredientReverse
  have hdpos : 0 < d.length := d.length_pos_of_degree_pos hr
  have hdvpos : 0 < d.contragredient.length := hdpos
  obtain ⟨hd, Q, hQ, hZQ⟩ := hZ
  obtain ⟨hQv, hQa⟩ := hQ.contragredient_of_pos hdpos (fun i => hsegment (d.segments i))
  have hZv : IsIrreducibleHead Q.contragredient.obj.representation
      Z.contragredient.obj.representation := hZQ.admissible_contragredient hG hQa
  have hZv' := hZv
  obtain ⟨hZirr, q, hq, -⟩ := hZv'
  have hχ : HasScalarCharacter Z.contragredient.obj.representation
      (Subgroup.center (G r).Extension).subtype ω⁻¹ :=
    hQv.hasCentralCharacter.of_surjective q hq
  -- The exhaustion clause realizes the contragredient by some multisegment.
  obtain ⟨f₀, hf₀c, hf₀⟩ := hcl.2.2.2.2.2.2.1.2 Z.contragredient ω⁻¹ hZirr hχ
  obtain ⟨f, hfm, hfprec, hfs⟩ := f₀.exists_isWordSorted hExpDual a ha
  have hweak₀ : f₀.multisegment.IsWeaklyEquivalent f.multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExpDual _ _).mpr (by rw [hfm])
  have hfc : f.IsCompatible ω⁻¹ := (hcl.2.1 f₀ f ω⁻¹ hweak₀).mp hf₀c
  have hsame : f₀.multisegment.SameSegments f.multisegment := by
    unfold KPMultisegment.SameSegments
    rw [hfm]
  have hf := hf₀.of_sameSegments hcl hfprec hfc hsame
  obtain ⟨-, P, hP, hZP⟩ := hf
  have hZP' := hZP
  obtain ⟨-, j, hj, -⟩ := hZP'
  -- The surjection from the dual product followed by the embedding into the product for `f`.
  have hA₁ := segmentWords_interleave_of_ne_zero_map hfac hskew hrad hdiag hmap hcochain hr
    f d.contragredient ω⁻¹ ω⁻¹ P Q.contragredient hP hQv (SmoothRep.ofHom (j.comp q))
    (ofHom_comp_ne_zero hZirr q hq j hj)
  have hA₂ : IsWordInterleaving dv.segmentWords f.segmentWords.flatten := by
    rw [segmentWords_contragredientReverse]
    exact hA₁.of_perm (List.reverse_perm _)
  -- Dualizing again gives a nonzero map in the opposite direction.
  have hfpos : 0 < f.length := f.length_pos_of_degree_pos hr
  obtain ⟨hPv, hPa⟩ := hP.contragredient_of_pos hfpos (fun i => hsegment' (f.segments i))
  obtain ⟨hQvv, hQva⟩ := hQv.contragredient_of_pos hdvpos
    (fun i => hsegment' (d.contragredient.segments i))
  have hZvv : IsIrreducibleHead P.contragredient.obj.representation
      Z.contragredient.contragredient.obj.representation := hZP.admissible_contragredient hG hPa
  have hZvv' : IsIrreducibleSocle Q.contragredient.contragredient.obj.representation
      Z.contragredient.contragredient.obj.representation := hZv.admissible_contragredient hG hQva
  obtain ⟨hZvvirr, q', hq', -⟩ := hZvv
  obtain ⟨-, j', hj', -⟩ := hZvv'
  have hB₁ := segmentWords_interleave_of_ne_zero_map hfac' hskew hrad hdiag hmap hcochain hr
    d.contragredient.contragredient f.contragredient ω⁻¹⁻¹ ω⁻¹⁻¹ Q.contragredient.contragredient
    P.contragredient hQvv hPv (SmoothRep.ofHom (j'.comp q'))
    (ofHom_comp_ne_zero hZvvirr q' hq' j' hj')
  have hB₂ : IsWordInterleaving f.segmentWords dv.segmentWords.flatten := by
    rw [segmentWords_contragredient, segmentWords_contragredient, flatten_map_reverse_map,
      ← segmentWords_contragredientReverse] at hB₁
    have h' : IsWordInterleaving
        ((f.segmentWords.map (List.map KPWeakClass.contragredient)).map List.reverse)
        ((dv.segmentWords.flatten).map KPWeakClass.contragredient).reverse := by
      simpa only [List.map_map, Function.comp_def] using hB₁
    exact h'.of_reverse.of_map KPWeakClass.contragredient_injective
  -- Mutual interleaving of sorted words.
  let := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D)
    (ε := ε.inverse) a
  have hinc (e : KPMultisegmentOrdering hn hA K H c D ε.inverse r) :
      ∀ v ∈ e.segmentWords, v.Pairwise (· < ·) := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (e.segments i).weakWord_pairwise_lt a ha
  have hW : dv.segmentWords = f.segmentWords :=
    eq_of_mutual_interleavings hs hfs dv.nil_not_mem_segmentWords f.nil_not_mem_segmentWords
      (hinc dv) (hinc f) hA₂ hB₂
  have hweak : dv.multisegment.IsWeaklyEquivalent f.multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExpDual _ _).mpr
      (dv.map_weakLabel_eq_of_segmentWords_eq f hW)
  -- Realize the Zelevinsky constituent of `dv` and identify it with the contragredient.
  have hdv : dv.IsPrecedenceOrdered := hd.contragredientReverse hunique'
  have hdvc : dv.IsCompatible ω⁻¹ := (hcl.2.1 dv f ω⁻¹ hweak).mpr hfc
  obtain ⟨P₁, hP₁⟩ := (hcl.2.2.1 dv ω⁻¹ hdv hdvc).1
  obtain ⟨Z₁, hZ₁, -, -⟩ := (hcl.2.2.2.2.1 dv ω⁻¹ hdv).1 P₁ hP₁
  have hiso := ((hcl.2.2.2.2.2.2.1.1 dv f ω⁻¹ ω⁻¹ Z₁ Z.contragredient ⟨hdv, P₁, hP₁, hZ₁⟩
    ⟨hfprec, P, hP, hZP⟩).1).mpr ⟨hweak, rfl⟩
  obtain ⟨e⟩ := hiso
  exact ⟨hdv, P₁, hP₁, hZ₁.of_targetEquiv (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e))⟩

set_option maxHeartbeats 4000000 in
include hfac hfac' hskew hrad hdiag hmap hcochain in
/-- **Contragredient of a Langlands constituent.** Let `d` be an allowed enumeration whose
dual decreasing words decrease lexicographically for the opposite order of weak classes.
Then the contragredient of the Langlands constituent of `d` at `ω` is the Langlands
constituent of the reversed dual enumeration at `ω⁻¹`. -/
theorem IsLanglandsHead.contragredientReverse_of_isDualHeadWordSorted
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε.inverse)
    (hrev' : KPHeadIsReversedSocle hn hA K H c D ε.inverse.inverse)
    (hclass : ∀ r, KPMultisegmentClassificationAtRank hn hA K H c D ε.inverse r)
    (hsegment : ∀ Δ : Seg, KPSegmentContragredientFormulas hn hA K H c D ε Δ)
    (hsegment' : ∀ Δ : DualSeg, KPSegmentContragredientFormulas hn hA K H c D ε.inverse Δ)
    (hunique' : KPReducibilityExponentUnique hn hA K H c D ε.inverse)
    (hExpDual : ∀ (Δ Ξ : DualSeg) (hr : Δ.val.rank = Ξ.val.rank),
      Δ.IsBaseWeaklyEquivalent Ξ hr → Δ.val.exponent = Ξ.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (hr : 0 < r) {d : Order r} (hs : d.IsDualHeadWordSorted a)
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε} (hL : d.IsLanglandsHead ω L) :
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    d.contragredientReverse.IsLanglandsHead ω⁻¹ L.contragredient := by
  let _ : TopologicalSpace (G r).Extension := (D r).topology
  let _ : IsTopologicalGroup (G r).Extension := (D r).isTopologicalGroup
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  let hG := kpCover_compactOpenCofinal (G r) (D r)
  have hcl := hclass r
  let dv := d.contragredientReverse
  have hdpos : 0 < d.length := d.length_pos_of_degree_pos hr
  have hdvpos : 0 < d.contragredient.length := hdpos
  obtain ⟨hd, Q, hQ, hLQ⟩ := hL
  obtain ⟨hQv, hQa⟩ := hQ.contragredient_of_pos hdpos (fun i => hsegment (d.segments i))
  have hLv : IsIrreducibleSocle Q.contragredient.obj.representation
      L.contragredient.obj.representation := hLQ.admissible_contragredient hG hQa
  have hLv' := hLv
  obtain ⟨hLirr, j, hj, -⟩ := hLv'
  have hχ : HasScalarCharacter L.contragredient.obj.representation
      (Subgroup.center (G r).Extension).subtype ω⁻¹ :=
    hQv.hasCentralCharacter.of_injective j hj
  -- The exhaustion clause realizes the contragredient by some multisegment.
  obtain ⟨f₀, hf₀c, hf₀⟩ := hcl.2.2.2.2.2.2.2.2 L.contragredient ω⁻¹ hLirr hχ
  obtain ⟨f, hfm, hfprec, hfs⟩ := f₀.exists_headWordAscending hExpDual a ha
  have hweak₀ : f₀.multisegment.IsWeaklyEquivalent f.multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExpDual _ _).mpr (by rw [hfm])
  have hfc : f.IsCompatible ω⁻¹ := (hcl.2.1 f₀ f ω⁻¹ hweak₀).mp hf₀c
  have hsame : f₀.multisegment.SameSegments f.multisegment := by
    unfold KPMultisegment.SameSegments
    rw [hfm]
  have hf := hf₀.of_sameSegments hcl hfprec hfc hsame
  obtain ⟨-, P, hP, hLP⟩ := hf
  have hLP' := hLP
  obtain ⟨-, p, hp, -⟩ := hLP'
  -- The quotient map of the product for `f` followed by the embedding into the dual product.
  have hA₁ := headSegmentWords_interleave_of_ne_zero_map hfac hskew hrad hdiag hmap hcochain
    hrev hr d.contragredient f ω⁻¹ ω⁻¹ Q.contragredient P hQv hP (SmoothRep.ofHom (j.comp p))
    (ofHom_comp_ne_zero hLirr p hp j hj)
  have hA₂ : IsWordInterleaving f.headSegmentWords.reverse
      d.contragredient.headSegmentWords.flatten :=
    hA₁.of_perm (List.reverse_perm _)
  -- Dualizing again gives a nonzero map in the opposite direction.
  have hfpos : 0 < f.length := f.length_pos_of_degree_pos hr
  obtain ⟨hPv, hPa⟩ := hP.contragredient_of_pos hfpos (fun i => hsegment' (f.segments i))
  obtain ⟨hQvv, hQva⟩ := hQv.contragredient_of_pos hdvpos
    (fun i => hsegment' (d.contragredient.segments i))
  have hLvv : IsIrreducibleHead Q.contragredient.contragredient.obj.representation
      L.contragredient.contragredient.obj.representation := hLv.admissible_contragredient hG hQva
  have hLvv' : IsIrreducibleSocle P.contragredient.obj.representation
      L.contragredient.contragredient.obj.representation := hLP.admissible_contragredient hG hPa
  obtain ⟨hLvvirr, q', hq', -⟩ := hLvv
  obtain ⟨-, j', hj', -⟩ := hLvv'
  have hB₁ := headSegmentWords_interleave_of_ne_zero_map hfac' hskew hrad hdiag hmap hcochain
    hrev' hr f.contragredient d.contragredient.contragredient ω⁻¹⁻¹ ω⁻¹⁻¹ P.contragredient
    Q.contragredient.contragredient hPv hQvv (SmoothRep.ofHom (j'.comp q'))
    (ofHom_comp_ne_zero hLvvirr q' hq' j' hj')
  have hB₂ : IsWordInterleaving d.contragredient.headSegmentWords
      f.headSegmentWords.reverse.flatten := by
    rw [headSegmentWords_contragredient f, headSegmentWords_contragredient d.contragredient,
      flatten_map_reverse_map] at hB₁
    have h' : IsWordInterleaving
        ((d.contragredient.headSegmentWords.map (List.map KPWeakClass.contragredient)).map
          List.reverse)
        ((f.headSegmentWords.reverse.flatten).map KPWeakClass.contragredient).reverse := by
      simpa only [List.map_map, Function.comp_def] using hB₁
    exact h'.of_reverse.of_map KPWeakClass.contragredient_injective
  -- Mutual interleaving of sorted words.
  let := oppositeClassOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε.inverse) a
  have hne (e : KPMultisegmentOrdering hn hA K H c D ε.inverse r) :
      [] ∉ e.headSegmentWords := by
    intro hv
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hv
    exact (e.segments i).weakWordDown_ne_nil' hi
  have hne' : [] ∉ f.headSegmentWords.reverse := by
    rw [List.mem_reverse]
    exact hne f
  have hinc (e : KPMultisegmentOrdering hn hA K H c D ε.inverse r) :
      ∀ v ∈ e.headSegmentWords, v.Pairwise (· < ·) := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (e.segments i).weakWordDown_pairwise_lt' a ha
  have hinc' : ∀ v ∈ f.headSegmentWords.reverse, v.Pairwise (· < ·) := by
    intro v hv
    exact hinc f v (List.mem_reverse.mp hv)
  have hfs' : f.headSegmentWords.reverse.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr hfs
  have hH : d.contragredient.headSegmentWords = f.headSegmentWords.reverse :=
    eq_of_mutual_interleavings hs hfs' (hne d.contragredient) hne' (hinc d.contragredient) hinc'
      hB₂ hA₂
  have hHv : dv.headSegmentWords = f.headSegmentWords := by
    rw [headSegmentWords_contragredientReverse, hH, List.reverse_reverse]
  have hW : dv.segmentWords = f.segmentWords := by
    rw [headSegmentWords_eq_map_reverse, headSegmentWords_eq_map_reverse] at hHv
    exact List.map_injective_iff.mpr List.reverse_injective hHv
  have hweak : dv.multisegment.IsWeaklyEquivalent f.multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExpDual _ _).mpr
      (dv.map_weakLabel_eq_of_segmentWords_eq f hW)
  -- Realize the Langlands constituent of `dv` and identify it with the contragredient.
  have hdv : dv.IsPrecedenceOrdered := hd.contragredientReverse hunique'
  have hdvc : dv.IsCompatible ω⁻¹ := (hcl.2.1 dv f ω⁻¹ hweak).mpr hfc
  obtain ⟨P₁, hP₁⟩ := (hcl.2.2.1 dv ω⁻¹ hdv hdvc).2
  obtain ⟨L₁, hL₁, -, -⟩ := (hcl.2.2.2.2.1 dv ω⁻¹ hdv).2 P₁ hP₁
  have hiso := ((hcl.2.2.2.2.2.2.2.1 dv f ω⁻¹ ω⁻¹ L₁ L.contragredient ⟨hdv, P₁, hP₁, hL₁⟩
    ⟨hfprec, P, hP, hLP⟩).1).mpr ⟨hweak, rfl⟩
  obtain ⟨e⟩ := hiso
  exact ⟨hdv, P₁, hP₁, hL₁.of_targetEquiv (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e))⟩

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

set_option maxHeartbeats 4000000 in
include hH hψ in
/-- The contragredient identities of Theorem 7.5 at a fixed degree for the
Hilbert-pairing family. -/
theorem kpMultisegmentContragredientAtRank_hilbertFamily (r : ℕ) :
    KPMultisegmentContragredientAtRank hn hA Kₕ H c D ε r := by
  by_cases hr0 : r = 0
  · subst r
    exact kpMultisegmentContragredient_rank_zero hn hA Kₕ H c D ε
  have hr : 0 < r := Nat.pos_of_ne_zero hr0
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (Gₕ r).Extension := (D r).isTopologicalGroup
  have hclassε := (kpMultisegmentClassification F n hζ hn hA H hH c hc ψ hψ D ε).2
  have hclass := (kpMultisegmentClassification F n hζ hn hA H hH c hc ψ hψ D ε.inverse).2
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  have hExpDual := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε.inverse
  have hunique : KPReducibilityExponentUnique hn hA Kₕ H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  have hunique' : KPReducibilityExponentUnique hn hA Kₕ H c D ε.inverse :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε.inverse
  have hsegment (Δ : KPCuspidalSegment hn hA Kₕ H c D ε) :
      KPSegmentContragredientFormulas hn hA Kₕ H c D ε Δ :=
    kpSegmentContragredientStatement_of_socleHead kpSegmentSocleHead F n hζ hn hA H hH c hc
      ψ hψ D ε Δ
  have hsegment' (Δ : KPCuspidalSegment hn hA Kₕ H c D ε.inverse) :
      KPSegmentContragredientFormulas hn hA Kₕ H c D ε.inverse Δ :=
    kpSegmentContragredientStatement_of_socleHead kpSegmentSocleHead F n hζ hn hA H hH c hc
      ψ hψ D ε.inverse Δ
  have hfac : KPTensorFactorsFor hn hA Kₕ H c D ε.inverse :=
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε.inverse
  have hfac' : KPTensorFactorsFor hn hA Kₕ H c D ε.inverse.inverse :=
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε.inverse.inverse
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have hdiag := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  unfold KPMultisegmentContragredientAtRank
  dsimp only
  intro d hd
  let dv := d.contragredientReverse
  have hdv : dv.IsPrecedenceOrdered := hd.contragredientReverse hunique'
  have hrel : d.multisegment.IsContragredient dv.multisegment := by
    simpa only [dv, KPMultisegmentOrdering.contragredientReverse_multisegment] using
      d.isContragredient_contragredient
  refine ⟨⟨dv, hrel, hdv⟩, ?_⟩
  intro d' hd' ω
  have hiff := d.isCompatible_iff_of_isContragredient ω (hclass r).2.1 hd'.1
  -- Moving to a reordering `d₁` of `d`, the dual realization transfers to `d'`.
  have htransfer (d₁ : KPMultisegmentOrdering hn hA Kₕ H c D ε r)
      (hm : d₁.multisegment = d.multisegment) :
      d₁.contragredientReverse.multisegment.SameSegments d'.multisegment := by
    have he : d₁.contragredientReverse.multisegment = d.contragredient.multisegment := by
      rw [KPMultisegmentOrdering.contragredientReverse_multisegment,
        KPMultisegmentOrdering.contragredient_multisegment,
        KPMultisegmentOrdering.contragredient_multisegment, hm]
    rw [he]
    exact d.sameSegments_contragredient_of_isContragredient hd'.1
  have hsame (d₁ : KPMultisegmentOrdering hn hA Kₕ H c D ε r)
      (hm : d₁.multisegment = d.multisegment) :
      d.multisegment.SameSegments d₁.multisegment := by
    unfold KPMultisegment.SameSegments
    rw [hm]
  have hweak (d₁ : KPMultisegmentOrdering hn hA Kₕ H c D ε r)
      (hm : d₁.multisegment = d.multisegment) :
      d.multisegment.IsWeaklyEquivalent d₁.multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr (by rw [hm])
  refine ⟨hiff, ?_, ?_⟩
  · intro Z hZ
    have hcompat : d.IsCompatible ω := by
      obtain ⟨-, Q, hQ, -⟩ := hZ
      exact KPMultisegmentOrdering.IsSocleProduct.isCompatible
        (kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ) hskew hrad hdiag hr hQ
    obtain ⟨d₁, hm, hd₁, hs₁⟩ :=
      d.exists_isWordSorted_contragredientReverse hunique hExpDual a ha
    have hc₁ := ((hclassε r).2.1 d d₁ ω (hweak d₁ hm)).mp hcompat
    have hZ₁ := hZ.of_sameSegments (hclassε r) hd₁ hc₁ (hsame d₁ hm)
    have hZv := KPMultisegmentOrdering.IsZelevinskySocle.contragredientReverse_of_isWordSorted
      hfac hfac' hskew hrad hdiag
      (fun s hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C)
      (fun _ _ _ _ => rfl) hclass hsegment hsegment' hunique' hExpDual a ha hr hs₁ hZ₁
    exact hZv.of_sameSegments (hclass r) hd'.2 (hiff.mp hcompat) (htransfer d₁ hm)
  · intro L hL
    have hcompat : d.IsCompatible ω := by
      obtain ⟨-, Q, hQ, -⟩ := hL
      exact KPMultisegmentOrdering.IsCosocleProduct.isCompatible
        (kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ) hskew hrad hdiag hr hQ
    obtain ⟨d₁, hm, hd₁, hs₁⟩ := d.exists_isDualHeadWordSorted hunique hExpDual a ha
    have hc₁ := ((hclassε r).2.1 d d₁ ω (hweak d₁ hm)).mp hcompat
    have hL₁ := hL.of_sameSegments (hclassε r) hd₁ hc₁ (hsame d₁ hm)
    have hLv :=
      KPMultisegmentOrdering.IsLanglandsHead.contragredientReverse_of_isDualHeadWordSorted
      hfac hfac' hskew hrad hdiag
      (fun s hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C)
      (fun _ _ _ _ => rfl)
      (kpHeadIsReversedSocle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε.inverse)
      (kpHeadIsReversedSocle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε.inverse.inverse)
      hclass hsegment hsegment' hunique' hExpDual a ha hr hs₁ hL₁
    exact hLv.of_sameSegments (hclass r) hd'.2 (hiff.mp hcompat) (htransfer d₁ hm)

end HilbertFamily

/-- **The contragredient identities** of Kaplan, Lapid and Zou, Theorem 7.5, for the
Hilbert-pairing family of Kazhdan–Patterson covers. -/
theorem kpMultisegmentContragredient : KPMultisegmentContragredientStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ
  dsimp only
  intro D ε r
  exact kpMultisegmentContragredientAtRank_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε r

end Langlands.KazhdanPatterson
