import Langlands.Covering.KazhdanPatterson.KPHeadWordSubquotient
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleUniqueness
import Mathlib.Data.List.Permutation

/-! # A well-founded order for comparing constituents of products of segment heads -/

noncomputable section

namespace Langlands.Combinatorics

variable {α : Type*}

theorem IsWordInterleaving.perm_flatten {l : List (List α)} {w : List α}
    (h : IsWordInterleaving l w) : w.Perm l.flatten := by
  induction h with
  | nil => exact List.Perm.refl _
  | @cons a v w rest words hp _ ih =>
    refine List.Perm.trans ?_ hp.flatten.symm
    cases v <;> simpa using List.Perm.cons a ih

/-- Lexicographic descent restricted to permutations of the same letters. -/
def WordPermLT [LinearOrder α] (w v : List α) : Prop := w.Perm v ∧ w < v

theorem wellFounded_wordPermLT [LinearOrder α] : WellFounded (WordPermLT (α := α)) := by
  classical
  apply WellFounded.wellFounded_iff_has_min.mpr
  rintro S ⟨x, hx⟩
  let T := x.permutations.toFinset.filter (· ∈ S)
  have hm (y : List α) : y ∈ T ↔ y.Perm x ∧ y ∈ S := by
    simp only [T, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  have hn : T.Nonempty := ⟨x, (hm x).mpr ⟨List.Perm.refl x, hx⟩⟩
  obtain ⟨m, hmt, hmin⟩ := T.exists_min_image id hn
  obtain ⟨hp, hs⟩ := (hm m).mp hmt
  exact ⟨m, hs, fun y hy h => (not_lt_of_ge (hmin y ((hm y).mpr ⟨h.1.trans hp, hy⟩))) h.2⟩

end Langlands.Combinatorics

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Combinatorics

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

local notation "Order" r => KPMultisegmentOrdering hn hA K H c D ε r
private abbrev dualLetterOrder (a : Fˣ) : LinearOrder (KPWeakClass hn K H c D ε) :=
  letI := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
  inferInstanceAs (LinearOrder (OrderDual (KPWeakClass hn K H c D ε)))

namespace KPMultisegmentOrdering

/-- Compare the words of dual segment heads. Only permutations are comparable. -/
def DualWordLT (a : Fˣ) {r : ℕ} (d d' : Order r) : Prop :=
  letI := dualLetterOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε.inverse) a
  WordPermLT d.contragredient.headSegmentWords.flatten d'.contragredient.headSegmentWords.flatten

theorem wellFounded_dualWordLT (a : Fˣ) (r : ℕ) :
    WellFounded (DualWordLT (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D)
      (ε := ε) (r := r) a) := by
  let := dualLetterOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε.inverse) a
  exact InvImage.wf (fun d : Order r => d.contragredient.headSegmentWords.flatten)
    wellFounded_wordPermLT

private theorem increasing_dualWords (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) {r : ℕ} (d : Order r) :
    letI := dualLetterOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε.inverse) a
    ∀ v ∈ d.contragredient.headSegmentWords, v.Pairwise (· < ·) := by
  intro v hv
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
  let Δ := d.contragredient.segments k
  apply List.pairwise_ofFn.mpr
  intro i j hij
  have h : Δ.val.length - 1 - j.val < Δ.val.length - 1 - i.val := by
    have hij' : i.val < j.val := hij
    have hj : j.val < Δ.val.length := j.isLt
    omega
  exact KPCuspidalSegment.memberWeakClass_lt a ha Δ h

private theorem nonempty_dualWords {r : ℕ} (d : Order r) :
    [] ∉ d.contragredient.headSegmentWords := by
  intro hv
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hv
  exact (d.contragredient.segments i).val.length_pos.ne' (List.ofFn_eq_nil_iff.mp hi)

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
/-- The subquotient comparison of sorted dual products gives strict word descent
or equality of the original weak multisegments. -/
theorem KPMultisegmentOrdering.dualWordLT_or_weaklyEquivalent
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (hr : 0 < r) (ds ds' : Order r)
    (hs : ds.IsDualHeadWordSorted a) (hs' : ds'.IsDualHeadWordSorted a)
    (ω ω' : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε.inverse)
    (hP : ds.contragredient.IsCosocleProduct ω P)
    (hP' : ds'.contragredient.IsCosocleProduct ω' P')
    (hcommon : P.HasSocleSubquotient P') :
    DualWordLT a ds ds' ∨ ds.multisegment.IsWeaklyEquivalent ds'.multisegment := by
  have h := headSegmentWords_interleave_of_socle_subquotient
    (kpHeadIsReversedSocle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε.inverse)
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε.inverse)
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)
    (fun s hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C)
    (fun _ _ _ _ => rfl) hr ds.contragredient ds'.contragredient ω ω' P P' hP hP' hcommon
  let := dualLetterOrder (hn := hn) (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε.inverse) a
  have hle := h.le_flatten_of_sorted _ (List.Perm.refl _) hs' ds'.nonempty_dualWords
    (ds'.increasing_dualWords a ha)
  rcases hle.lt_or_eq with hlt | he
  · exact Or.inl ⟨h.perm_flatten, hlt⟩
  right
  have hw : ds.contragredient.headSegmentWords = ds'.contragredient.headSegmentWords := by
    rw [← splitBy_lt_flatten_of_sorted _ hs ds.nonempty_dualWords (ds.increasing_dualWords a ha),
      ← splitBy_lt_flatten_of_sorted _ hs' ds'.nonempty_dualWords (ds'.increasing_dualWords a ha), he]
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  have hExpDual := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε.inverse
  have hu : KPReducibilityExponentUnique hn hA Kₕ H c D ε.inverse :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε.inverse
  have huu : KPReducibilityExponentUnique hn hA Kₕ H c D ε.inverse.inverse :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε.inverse.inverse
  have hl := ds.map_weakLabel_eq_of_dualHeadSegmentWords_eq hExp hExpDual hu huu ds' hw
  exact (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr hl

end HilbertFamily

end Langlands.KazhdanPatterson
