import Langlands.Covering.KazhdanPatterson.KPMixedRankJacquetWords
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordRecognition
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitProducts
import Langlands.Tactic.KernelApplication

/-! # Recognition of multisegment words at arbitrary cuspidal ranks -/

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

/-- Two genuine representations share an irreducible subrepresentation if one
genuine irreducible representation embeds in both. -/
def KPGenuineSmoothRep.HasCommonIrreducibleSubrepresentation
    {r : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {T : TopologicalSpace σ.Extension}
    (P P' : KPGenuineSmoothRep.{u, u} σ T ε) : Prop :=
  letI := T
  ∃ Y : KPGenuineSmoothRep.{u, u} σ T ε,
    Y.obj.IsIrreducible ∧ Y.obj.IsSubrepresentation P.obj ∧ Y.obj.IsSubrepresentation P'.obj

set_option maxHeartbeats 2500000 in
/-- Two products with a common irreducible subrepresentation give a conjugate
of one inducing cuspidal datum as a refined Jacquet quotient of the other
product's inducing representation, when both products embed in cuspidal
inductions. -/
theorem exists_refinedJacquetConjugate_of_common_subrepresentation
    {r : ℕ} (C C' B : BlockShape r) (I I' : Finset (Fin (r - 1)))
    (hI : kpRootShape r I = C) (hI' : kpRootShape r I' = C')
    (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε C)
    (τ' : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε C')
    (A : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
    (hτ : letI := (D r).topology; τ.obj.IsIrreducible)
    (hτ' : letI := (D r).topology; τ'.obj.IsIrreducible)
    (hA : letI := (D r).topology; A.obj.IsIrreducible)
    (hτc : letI := (D r).topology; IsKPLeviQuasicuspidal (G r) (D r) hn C τ.obj.representation)
    (hτ'c : letI := (D r).topology; IsKPLeviQuasicuspidal (G r) (D r) hn C' τ'.obj.representation)
    (P P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hcommon : P.HasCommonIrreducibleSubrepresentation P')
    (eP' : P' ≅ (kpNormalizedInduction (G r) (D r) hn ε B).obj A)
    (hP : letI := (D r).topology;
      (SmoothRep.pullback (kpWholeLeviEquiv (G r) (D r)) P.obj).IsSubrepresentation
        ((kpLeviInduction.{u, u} (G r) (D r) hn (Finset.subset_univ I)).obj
          (SmoothRep.pullback (kpShapeLeviEquiv (G r) (D r) I hI) τ.obj)))
    (hP' : letI := (D r).topology;
      (SmoothRep.pullback (kpWholeLeviEquiv (G r) (D r)) P'.obj).IsSubrepresentation
        ((kpLeviInduction.{u, u} (G r) (D r) hn (Finset.subset_univ I')).obj
          (SmoothRep.pullback (kpShapeLeviEquiv (G r) (D r) I' hI') τ'.obj))) :
    HasKPRefinedJacquetConjugate (G r) (D r) hn ε B C A τ := by
  let _ : TopologicalSpace (G r).Extension := (D r).topology
  let k := kpWholeLeviEquiv (G r) (D r)
  let τI := SmoothRep.pullback (kpShapeLeviEquiv (G r) (D r) I hI) τ.obj
  let τI' := SmoothRep.pullback (kpShapeLeviEquiv (G r) (D r) I' hI') τ'.obj
  obtain ⟨Y, hY, hYP, hYP'⟩ := hcommon
  let Yk := SmoothRep.pullback k Y.obj
  let Pk' := SmoothRep.pullback k P'.obj
  have hτI : τI.IsIrreducible := (smoothPullback_isIrreducible_iff _ _).mpr hτ
  have hτI' : τI'.IsIrreducible := (smoothPullback_isIrreducible_iff _ _).mpr hτ'
  have hYk : Yk.IsIrreducible := (smoothPullback_isIrreducible_iff _ _).mpr hY
  note_term hc := isKPStandardCuspidal_of_shape (G r) (D r) hn I hI τ.obj hτc
  note_term hc' := isKPStandardCuspidal_of_shape (G r) (D r) hn I' hI' τ'.obj hτ'c
  obtain ⟨j, hj⟩ := hYP
  obtain ⟨j', hj'⟩ := hYP'
  obtain ⟨g, hg⟩ := hP
  have h1 : Yk.IsSubrepresentation
      ((kpLeviInduction.{u, u} (G r) (D r) hn (Finset.subset_univ I)).obj τI) :=
    ⟨(SmoothRep.pullbackFunctor k).map j ≫ g, hg.comp hj⟩
  have h2 : Yk.IsSubrepresentation Pk' := ⟨(SmoothRep.pullbackFunctor k).map j', hj'⟩
  note_term hex := exists_ne_zero_induction_map_of_common_subrepresentation (G r) (D r) hn
    I I' τI τI' hτI hτI' hc hc' Yk Pk' hYk h1 h2 hP'
  obtain ⟨f, hf⟩ := hex
  let J := BlockShape.leviRootSubsetEquiv r B
  have hJ : kpRootShape r J = B := kpRootShape_leviRootSubsetEquiv r B
  let e : Pk' ≅ _ := (SmoothRep.pullbackFunctor k).mapIso ((ObjectProperty.ι _).mapIso eP') ≪≫
    kpNormalizedInductionShapeIso (G r) (D r) hn ε J hJ A
  have hf' : e.inv ≫ f ≠ 0 := by
    intro hz
    apply hf
    exact (cancel_epi e.inv).mp (hz.trans Limits.comp_zero.symm)
  exact exists_refinedJacquet_conjugate_of_induced_map (G r) (D r) hn ε B C I J hI hJ
    A hA τ hτ hτc (e.inv ≫ f) hf'

namespace KPMultisegmentOrdering

variable (hfac : KPTensorFactorsFor hn hA K H c D ε)
  (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
  (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
  (hdiag : ∀ k (t v : Fin k → Fˣ),
    ((K k).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c))
      (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
  (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)

include hfac in
private theorem hasKPWeakCuspidalRank_of_segmentSocle
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) :
    HasKPWeakCuspidalRank (hn := hn) (hA := hA) Z Δ.val.rank := by
  obtain ⟨Δ, ⟨hbase, hquasi⟩, _⟩ := Δ
  exact hZ.hasKPWeakCuspidalRank hfac Δ hbase hquasi

set_option maxHeartbeats 3500000 in
include hfac hskew hrad hdiag hmap hcochain in
/-- If two products of segment socles have a common irreducible subrepresentation,
the concatenation for the first product is an interleaving of the segment
words for the second product. -/
theorem segmentWords_interleave_of_common_subrepresentation
    {r : ℕ} (hr : 0 < r) (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω ω' : Subgroup.center (G r).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hP : d.IsSocleProduct ω P) (hP' : d'.IsSocleProduct ω' P')
    (hcommon : P.HasCommonIrreducibleSubrepresentation P') :
    IsWordInterleaving d'.segmentWords d.segmentWords.flatten := by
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
  have ht := exists_injective_kpLeviInduction_of_isSocleProduct
    (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
    hskew hrad hdiag hmap hcochain hr d I hI hIJ hC ω P hP
  have ht' := exists_injective_kpLeviInduction_of_isSocleProduct
    (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
    hskew hrad hdiag hmap hcochain hr d' I' hI' hIJ' hC' ω' P' hP'
  obtain ⟨τ, hτ, hg⟩ := ht
  obtain ⟨τ', hτ', hg'⟩ := ht'
  obtain ⟨hB, π, hπ, mB, A, hAτ, ⟨eP'⟩⟩ | ⟨hempty, _⟩ := hP'
  swap
  · exact False.elim ((d'.length_pos_of_degree_pos hr).ne' hempty)
  have hτc := kpMetaplecticTensor_quasicuspidal
    (hτ := hτ) (hFactors := d.cuspidalFamily_isKPQuasicuspidal)
  have hτ'c := kpMetaplecticTensor_quasicuspidal
    (hτ := hτ') (hFactors := d'.cuspidalFamily_isKPQuasicuspidal)
  have hconj := exists_refinedJacquetConjugate_of_common_subrepresentation
    C C' d'.shape I I' hI hI' τ τ' A hτ.1 hτ'.1 hAτ.1
    hτc hτ'c P P' hcommon eP' hg hg'
  let q (i : Fin d'.length) := (d'.segments i).val.rank
  have hq (i : Fin d'.length) : 0 < q i := (d'.segments i).val.rank_pos
  have hπirr (i : Fin d'.length) :
      letI := (D (d'.shape.size i)).topology; (π i).obj.IsIrreducible :=
    IsKPSegmentSocle.isIrreducible (Δ := (d'.segments i).val) (hπ i).choose_spec
  have hπrank (i : Fin d'.length) : HasKPWeakCuspidalRank (hn := hn) (hA := hA) (π i) (q i) :=
    hasKPWeakCuspidalRank_of_segmentSocle hfac (d'.segments i) (hπ i).choose_spec
  let letter (p : Σ i : Fin d'.length, Fin (d'.cuspidalRefinement i).length) :=
    (d'.segments p.1).memberWeakClass p.2
  have hword : HasKPRefinedJacquetWord (hA := hA) d'.shape d'.cuspidalRefinement A letter := by
    intro α hα m hF ωX X hX φ hφ p
    exact weakClass_eq_memberWeakClass_of_refinedJacquet hfac hskew hrad hdiag hmap hcochain
      d' hB π hπ mB ω' A hAτ α hα m hF ωX X hX φ hφ p.1 p.2
  rw [← d.cuspidalWord_eq_flatten]
  exact isWordInterleaving_of_refinedJacquetConjugate hmap hcochain hr d'.shape C
    hB hC d'.cuspidalRefinement q hq (fun _ _ => rfl) π hπirr hπrank mB ω' A hAτ
    d.cuspidalFactors d.cuspidalFamily_isIrreducible (hmap _ hr _) ω τ hτ letter hword hconj

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
