import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordRecognition
import Langlands.Covering.KazhdanPatterson.KPMultisegmentPrecedenceOrder
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWeakLabels
import Langlands.Combinatorics.IncreasingWordsInterleaving
import Mathlib.SetTheory.Cardinal.Order

/-! # Sorted segment words determine the segments of a common socle -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Combinatorics (IsWordInterleaving eq_of_mutual_interleavings)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

namespace KPWeakClass

/-- The norm of the scalar by which the canonical lift of `a ^ n I` acts on a chosen
representative of a weak class. -/
def scalarNorm (a : Fˣ) (x : KPWeakClass hn K H c D ε) : ℝ :=
  letI := (D x.1).topology
  ‖scalarPowerClassValue (𝒢) D n a ⟨x.1, (Quotient.out x.2).1.obj.isoClass⟩‖

/-- The sort key of a weak class: the negative scalar norm, then an injective cardinal label. -/
def orderKey (a : Fˣ) (x : KPWeakClass hn K H c D ε) : ℝ ×ₗ Cardinal.{u + 1} :=
  toLex (-x.scalarNorm a, embeddingToCardinal x)

/-- Distinct weak classes have distinct keys. -/
theorem orderKey_injective (a : Fˣ) :
    Function.Injective (orderKey (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a) :=
  fun _ _ h => embeddingToCardinal.injective (congrArg (fun p => (ofLex p).2) h)

/-- The linear order on weak classes given by `orderKey`. -/
@[instance_reducible]
def linearOrder (a : Fˣ) : LinearOrder (KPWeakClass hn K H c D ε) :=
  LinearOrder.lift' (orderKey a) (orderKey_injective a)

end KPWeakClass

namespace KPCuspidalSegment

/-- The scalar norm of the weak class of a member is the scalar norm of the member. -/
theorem scalarNorm_memberWeakClass (a : Fˣ) (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (i : ℕ) :
    (Δ.memberWeakClass i).scalarNorm a =
      ‖scalarPowerClassValue (𝒢) D n a (Δ.memberClass i)‖ := by
  have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  let _ : TopologicalSpace ((𝒢) Δ.val.rank).Extension := (D Δ.val.rank).topology
  let S := kpWeakEquivalenceSetoid (inl ((𝒢) Δ.val.rank)) (projection ((𝒢) Δ.val.rank))
    (D Δ.val.rank).continuous_projection (projection_inl ((𝒢) Δ.val.rank)) n hn ε
  let x : KPIrreducibleGenuineRep (inl ((𝒢) Δ.val.rank)) ε :=
    ⟨Δ.val.member i, Δ.val.member_isIrreducible i Δ.property.1.1⟩
  have hrel := Quotient.mk_out (s := S) x
  exact congrArg norm (scalarPowerClassValue_eq_of_weakEquivalence (𝒢) D n hA ε hn a _ _
    (Quotient.out (Quotient.mk S x)).2 hrel)

/-- Later members of a segment have larger weak classes. -/
theorem memberWeakClass_lt (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) {i j : ℕ} (hij : i < j) :
    letI := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
    Δ.memberWeakClass i < Δ.memberWeakClass j := by
  have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  change KPWeakClass.orderKey a _ < KPWeakClass.orderKey a _
  rw [KPWeakClass.orderKey, KPWeakClass.orderKey, Prod.Lex.toLex_lt_toLex]
  left
  rw [scalarNorm_memberWeakClass, scalarNorm_memberWeakClass]
  exact neg_lt_neg (memberScalarNorm_strictAnti a ha Δ hij)

/-- The word of a segment is strictly increasing. -/
theorem weakWord_pairwise_lt (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    letI := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
    Δ.weakWord.Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr fun _ _ hij => memberWeakClass_lt a ha Δ hij

/-- The word of a segment is nonempty. -/
theorem weakWord_ne_nil (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) : Δ.weakWord ≠ [] :=
  fun h => Δ.val.length_pos.ne' (List.ofFn_eq_nil_iff.mp h)

/-- The first letter of the word of a segment is the class of its member at index `0`. -/
theorem weakWord_head (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.weakWord.head Δ.weakWord_ne_nil = Δ.memberWeakClass 0 :=
  List.head_ofFn _

/-- If `Δ` weakly precedes `Δ'`, the word of `Δ` is lexicographically smaller. -/
theorem weakWord_lt_of_weaklyPrecedes
    (hExp : ∀ (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ.WeaklyPrecedes Δ') :
    letI := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
    Δ.weakWord < Δ'.weakWord := by
  have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  let := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
  have hlt : Δ.memberWeakClass 0 < Δ'.memberWeakClass 0 := by
    change KPWeakClass.orderKey a _ < KPWeakClass.orderKey a _
    rw [KPWeakClass.orderKey, KPWeakClass.orderKey, Prod.Lex.toLex_lt_toLex]
    left
    rw [scalarNorm_memberWeakClass, scalarNorm_memberWeakClass]
    exact neg_lt_neg (segmentFirstMemberNorm_lt_of_weaklyPrecedes hExp a ha h)
  rw [← List.cons_head_tail Δ.weakWord_ne_nil, ← List.cons_head_tail Δ'.weakWord_ne_nil,
    weakWord_head, weakWord_head]
  exact List.Lex.rel hlt

/-- The word of a segment determines its label. -/
theorem weakLabel_eq_of_weakWord_eq {Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (h : Δ.weakWord = Δ'.weakWord) : Δ.weakLabel = Δ'.weakLabel := by
  have hl : Δ.val.length = Δ'.val.length := by
    simpa only [weakWord, List.length_ofFn] using congrArg List.length h
  have hh : Δ.memberWeakClass 0 = Δ'.memberWeakClass 0 := by
    rw [← weakWord_head, ← weakWord_head]
    simp only [h]
  exact Prod.ext hl hh

end KPCuspidalSegment

namespace KPMultisegmentOrdering

/-- The segment words of `d` decrease lexicographically for the order of weak classes
attached to `a`. -/
def IsWordSorted (a : Fˣ) {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : Prop :=
  letI := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
  d.segmentWords.Pairwise (· ≥ ·)

/-- No segment word of an ordering is empty. -/
theorem nil_not_mem_segmentWords {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    [] ∉ d.segmentWords := by
  intro h
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
  exact (d.segments i).weakWord_ne_nil hi

/-- Orderings with equal segment words have equal multisets of segment labels. -/
theorem map_weakLabel_eq_of_segmentWords_eq {r r' : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r')
    (h : d.segmentWords = d'.segmentWords) :
    d.multisegment.map KPCuspidalSegment.weakLabel =
      d'.multisegment.map KPCuspidalSegment.weakLabel := by
  have hl : d.length = d'.length := by
    simpa only [segmentWords, List.length_ofFn] using congrArg List.length h
  have hlist : List.ofFn (fun i => (d.segments i).weakLabel) =
      List.ofFn (fun i => (d'.segments i).weakLabel) := by
    apply List.ext_getElem (by simp only [List.length_ofFn, hl])
    intro k hk _
    rw [List.length_ofFn] at hk
    have hw := List.getElem_of_eq h (by simpa only [segmentWords, List.length_ofFn] using hk)
    simp only [segmentWords, List.getElem_ofFn] at hw
    simp only [List.getElem_ofFn]
    exact KPCuspidalSegment.weakLabel_eq_of_weakWord_eq hw
  simp only [multisegment, Multiset.map_coe, List.map_ofFn, Function.comp_def, hlist]

/-- Every ordering has a reordering of the same segments with lexicographically decreasing
segment words, and such a reordering is allowed. -/
theorem exists_isWordSorted
    (hExp : ∀ (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    ∃ d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r,
      d'.multisegment = d.multisegment ∧ d'.IsPrecedenceOrdered ∧ d'.IsWordSorted a := by
  let := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
  let R : KPCuspidalSegment.{u, u} hn hA K H c D ε → KPCuspidalSegment.{u, u} hn hA K H c D ε →
      Prop := fun Δ Δ' => Δ'.weakWord ≤ Δ.weakWord
  let : Std.Total R := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans (KPCuspidalSegment.{u, u} hn hA K H c D ε) R :=
    ⟨fun _ _ _ h₁ h₂ => le_trans h₂ h₁⟩
  let l := (List.ofFn d.segments).mergeSort (R · ·)
  have hm : (l : KPMultisegment.{u, u} hn hA K H c D ε) = d.multisegment :=
    Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)
  have hsorted : l.Pairwise R := List.pairwise_mergeSort' R _
  have hsum : ∑ i : Fin l.length, (l.get i).val.degree = r := by
    rw [← d.multisegment_degree, ← hm]
    have h := congrArg List.sum (List.ofFn_getElem_eq_map l (fun Δ => Δ.val.degree))
    simpa only [KPMultisegment.degree, Multiset.map_coe, Multiset.sum_coe, List.sum_ofFn,
      List.get_eq_getElem] using h
  refine ⟨⟨l.length, l.get, hsum⟩, ?_, ?_, ?_⟩
  · change (List.ofFn l.get : KPMultisegment.{u, u} hn hA K H c D ε) = _
    rw [List.ofFn_get, hm]
  · intro i j hij hprec
    exact not_lt_of_ge (hsorted.rel_get_of_lt hij)
      (KPCuspidalSegment.weakWord_lt_of_weaklyPrecedes hExp a ha hprec)
  · change (List.ofFn fun i => (l.get i).weakWord).Pairwise (· ≥ ·)
    exact List.pairwise_ofFn.mpr fun _ _ hij => hsorted.rel_get_of_lt hij

/-- **Equality of sorted segment words.** If an irreducible representation embeds into socle
products along two orderings of uniform cuspidal rank whose segment words are sorted for the
order attached to `a`, the two orderings have the same list of segment words. -/
theorem segmentWords_eq_of_injective
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀) (hrank' : ∀ i, (d'.segments i).val.rank = d₀)
    (hs : d.IsWordSorted a) (hs' : d'.IsWordSorted a)
    (ω ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsSocleProduct ω P) (hP' : d'.IsSocleProduct ω' P')
    (π : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hπ : letI := (D (N * d₀)).topology; π.obj.IsIrreducible)
    (j : letI := (D (N * d₀)).topology; π.obj ⟶ P.obj)
    (hj : letI := (D (N * d₀)).topology; Function.Injective (SmoothRep.hom j))
    (j' : letI := (D (N * d₀)).topology; π.obj ⟶ P'.obj)
    (hj' : letI := (D (N * d₀)).topology; Function.Injective (SmoothRep.hom j')) :
    d.segmentWords = d'.segmentWords := by
  have h₁ := segmentWords_flatten_isWordInterleaving_of_injective hfac hskew hrad hdiag hmap
    hcochain hd hN d d' hrank hrank' ω ω' P P' hP hP' π hπ j hj j' hj'
  have h₂ := segmentWords_flatten_isWordInterleaving_of_injective hfac hskew hrad hdiag hmap
    hcochain hd hN d' d hrank' hrank ω' ω P' P hP' hP π hπ j' hj' j hj
  let := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
  have hi (e : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀)) :
      ∀ v ∈ e.segmentWords, v.Pairwise (· < ·) := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (e.segments i).weakWord_pairwise_lt a ha
  exact eq_of_mutual_interleavings hs hs' d.nil_not_mem_segmentWords
    d'.nil_not_mem_segmentWords (hi d) (hi d') h₂ h₁

/-- **Weak equivalence from a common irreducible subrepresentation.** If an irreducible
representation embeds into socle products along two orderings of uniform cuspidal rank whose
segment words are sorted for the order attached to `a`, the two multisegments are weakly
equivalent. -/
theorem isWeaklyEquivalent_of_injective [NeZero n]
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    (hExp : ∀ (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀) (hrank' : ∀ i, (d'.segments i).val.rank = d₀)
    (hs : d.IsWordSorted a) (hs' : d'.IsWordSorted a)
    (ω ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsSocleProduct ω P) (hP' : d'.IsSocleProduct ω' P')
    (π : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hπ : letI := (D (N * d₀)).topology; π.obj.IsIrreducible)
    (j : letI := (D (N * d₀)).topology; π.obj ⟶ P.obj)
    (hj : letI := (D (N * d₀)).topology; Function.Injective (SmoothRep.hom j))
    (j' : letI := (D (N * d₀)).topology; π.obj ⟶ P'.obj)
    (hj' : letI := (D (N * d₀)).topology; Function.Injective (SmoothRep.hom j')) :
    d.multisegment.IsWeaklyEquivalent d'.multisegment :=
  (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr
    (map_weakLabel_eq_of_segmentWords_eq d d'
      (segmentWords_eq_of_injective hfac hskew hrad hdiag hmap hcochain a ha hd hN d d' hrank
        hrank' hs hs' ω ω' P P' hP hP' π hπ j hj j' hj'))

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
