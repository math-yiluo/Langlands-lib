import Langlands.Covering.KazhdanPatterson.KPMixedRankMultisegmentWords
import Langlands.Covering.KazhdanPatterson.KPMultisegmentHeadJacquetWords

/-! # Recognition of Langlands words at arbitrary cuspidal ranks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Combinatorics (IsWordInterleaving)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

namespace KPMultisegmentOrdering

/-- The weak classes of the members on the cuspidal shape, with the members
of each segment taken in decreasing order. -/
def headCuspidalWord {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    List (KPWeakClass hn K H c D ε) :=
  List.ofFn fun k =>
    kpWeakClassOf hn K H c D ε (d.cuspidalFactorsDown k) (d.cuspidalFamilyDown_isIrreducible k)

/-- The head cuspidal word is the concatenation of the decreasing segment
words. -/
theorem headCuspidalWord_eq_flatten {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    d.headCuspidalWord = d.headSegmentWords.flatten := by
  have h := ofFn_comp_flattenBlockEquiv_symm d.shape d.cuspidalRefinement
    (fun p => (d.segments p.1).memberWeakClass ((d.segments p.1).val.length - 1 - p.2))
  have hword : d.headCuspidalWord = List.ofFn fun k =>
      let p := (d.shape.flattenBlockEquiv d.cuspidalRefinement).symm k
      (d.segments p.1).memberWeakClass ((d.segments p.1).val.length - 1 - p.2) := by
    unfold headCuspidalWord
    congr 1
  exact (hword.trans h).trans rfl

variable (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
  (hfac : KPTensorFactorsFor hn hA K H c D ε)
  (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
  (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
  (hdiag : ∀ k (t v : Fin k → Fˣ),
    ((K k).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c))
      (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
  (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)

include hrev hfac in
private theorem isIrreducible_and_hasKPWeakCuspidalRank_of_segmentHead
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ.val ω L) :
    (letI := (D Δ.val.degree).topology; L.obj.IsIrreducible) ∧
      HasKPWeakCuspidalRank (hn := hn) (hA := hA) L Δ.val.rank := by
  have hZ := hrev Δ ω L hL
  obtain ⟨Δ, ⟨hbase, hquasi⟩, _⟩ := Δ
  exact ⟨IsKPSegmentSocle.isIrreducible (Δ := Δ.reverse) hZ,
    IsKPSegmentSocle.hasKPWeakCuspidalRank hfac Δ.reverse hbase hquasi hZ⟩

set_option maxHeartbeats 3500000 in
include hrev hfac hskew hrad hdiag hmap hcochain in
/-- If two products of segment heads have a common irreducible
subrepresentation, the concatenation of the decreasing words for the first
product is an interleaving of the decreasing words for the second product. -/
theorem headSegmentWords_interleave_of_common_subrepresentation
    {r : ℕ} (hr : 0 < r) (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω ω' : Subgroup.center (G r).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hP : d.IsCosocleProduct ω P) (hP' : d'.IsCosocleProduct ω' P')
    (hcommon : P.HasCommonIrreducibleSubrepresentation P') :
    IsWordInterleaving d'.headSegmentWords d.headSegmentWords.flatten := by
  let _ : TopologicalSpace (G r).Extension := (D r).topology
  let C := d.shape.flatten d.cuspidalRefinement
  let C' := d'.shape.flatten d'.cuspidalRefinement
  let I := BlockShape.leviRootSubsetEquiv r C
  let I' := BlockShape.leviRootSubsetEquiv r C'
  have hI : kpRootShape r I = C := kpRootShape_leviRootSubsetEquiv _ _
  have hI' : kpRootShape r I' = C' := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : I ⊆ BlockShape.leviRootSubsetEquiv r d.shape :=
    leviRootSubsetEquiv_flatten_subset d.shape d.cuspidalRefinement
  have hIJ' : I' ⊆ BlockShape.leviRootSubsetEquiv r d'.shape :=
    leviRootSubsetEquiv_flatten_subset d'.shape d'.cuspidalRefinement
  have hC : 0 < C.length := CuspidalSupport.length_pos_of_pos _ hr
  have hC' : 0 < C'.length := CuspidalSupport.length_pos_of_pos _ hr
  have ht := exists_injective_kpLeviInduction_of_isCosocleProduct
    (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
    hrev hskew hrad hdiag hmap hcochain hr d I hI hIJ hC ω P hP
  have ht' := exists_injective_kpLeviInduction_of_isCosocleProduct
    (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
    hrev hskew hrad hdiag hmap hcochain hr d' I' hI' hIJ' hC' ω' P' hP'
  obtain ⟨τ, hτ, hg⟩ := ht
  obtain ⟨τ', hτ', hg'⟩ := ht'
  obtain ⟨hB, π, hπ, mB, A, hAτ, ⟨eP'⟩⟩ | ⟨hempty, _⟩ := hP'
  swap
  · exact False.elim ((d'.length_pos_of_degree_pos hr).ne' hempty)
  have hτc := kpMetaplecticTensor_quasicuspidal
    (hτ := hτ) (hFactors := d.cuspidalFamilyDown_isKPQuasicuspidal)
  have hτ'c := kpMetaplecticTensor_quasicuspidal
    (hτ := hτ') (hFactors := d'.cuspidalFamilyDown_isKPQuasicuspidal)
  have hconj := exists_refinedJacquetConjugate_of_common_subrepresentation
    C C' d'.shape I I' hI hI' τ τ' A hτ.1 hτ'.1 hAτ.1
    hτc hτ'c P P' hcommon eP' hg hg'
  let q (i : Fin d'.length) := (d'.segments i).val.rank
  have hq (i : Fin d'.length) : 0 < q i := (d'.segments i).val.rank_pos
  have hπdata (i : Fin d'.length) :=
    isIrreducible_and_hasKPWeakCuspidalRank_of_segmentHead hrev hfac (d'.segments i) (hπ i).choose_spec
  let letter (p : Σ i : Fin d'.length, Fin (d'.cuspidalRefinement i).length) :=
    (d'.segments p.1).memberWeakClass ((d'.segments p.1).val.length - 1 - p.2)
  have hword : HasKPRefinedJacquetWord (hA := hA) d'.shape d'.cuspidalRefinement A letter := by
    intro α hα m hF ωX X hX φ hφ p
    exact weakClass_eq_memberWeakClass_of_refinedJacquet_head hrev hfac hskew hrad hdiag hmap hcochain
      d' hB π hπ mB ω' A hAτ α hα m hF ωX X hX φ hφ p.1 p.2
  rw [← d.headCuspidalWord_eq_flatten]
  exact isWordInterleaving_of_refinedJacquetConjugate hmap hcochain hr d'.shape C
    hB hC d'.cuspidalRefinement q hq (fun _ _ => rfl) π (fun i => (hπdata i).1)
    (fun i => (hπdata i).2) mB ω' A hAτ
    d.cuspidalFactorsDown d.cuspidalFamilyDown_isIrreducible (hmap _ hr _) ω τ hτ letter hword hconj

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
