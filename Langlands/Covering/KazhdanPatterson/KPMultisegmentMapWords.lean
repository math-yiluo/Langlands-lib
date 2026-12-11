import Langlands.Covering.KazhdanPatterson.KPMixedRankMultisegmentHeadWords

/-! # Segment words along nonzero maps of products -/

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

set_option maxHeartbeats 2500000 in
/-- A nonzero map from an induced representation to a representation embedded
in a cuspidal induction gives a conjugate of the cuspidal inducing datum as a
refined Jacquet quotient of the inducing representation of the source. -/
theorem exists_refinedJacquetConjugate_of_ne_zero_map
    {r : ℕ} (C B : BlockShape r) (I : Finset (Fin (r - 1)))
    (hI : kpRootShape r I = C)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε C)
    (A : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
    (hτ : letI := (D r).topology; τ.obj.IsIrreducible)
    (hA : letI := (D r).topology; A.obj.IsIrreducible)
    (hτc : letI := (D r).topology; IsKPLeviQuasicuspidal (G r) (D r) hn C τ.obj.representation)
    (P P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (f : P'.obj ⟶ P.obj) (hf : f ≠ 0)
    (eP' : P' ≅ (kpNormalizedInduction (G r) (D r) hn ε B).obj A)
    (hP : letI := (D r).topology;
      (SmoothRep.pullback (kpWholeLeviEquiv (G r) (D r)) P.obj).IsSubrepresentation
        ((kpLeviInduction.{u, u} (G r) (D r) hn (Finset.subset_univ I)).obj
          (SmoothRep.pullback (kpShapeLeviEquiv (G r) (D r) I hI) τ.obj))) :
    HasKPRefinedJacquetConjugate (G r) (D r) hn ε B C A τ := by
  let _ : TopologicalSpace (G r).Extension := (D r).topology
  let k := kpWholeLeviEquiv (G r) (D r)
  obtain ⟨g, hg⟩ := hP
  let J := BlockShape.leviRootSubsetEquiv r B
  have hJ : kpRootShape r J = B := kpRootShape_leviRootSubsetEquiv r B
  let e : SmoothRep.pullback k P'.obj ≅ _ :=
    (SmoothRep.pullbackFunctor k).mapIso ((ObjectProperty.ι _).mapIso eP') ≪≫
      kpNormalizedInductionShapeIso (G r) (D r) hn ε J hJ A
  have hfg : (SmoothRep.pullbackFunctor k).map f ≫ g ≠ 0 := by
    intro hz
    apply hf
    have hzero : SmoothRep.hom f = 0 := by
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      apply hg
      have hv : SmoothRep.hom ((SmoothRep.pullbackFunctor k).map f ≫ g) v = 0 := by
        rw [hz]
        try rfl
      exact hv.trans (map_zero _).symm
    rw [← SmoothRep.ofHom_hom f, hzero]
    rfl
  have hf' : e.inv ≫ ((SmoothRep.pullbackFunctor k).map f ≫ g) ≠ 0 := by
    intro hz
    apply hfg
    exact (cancel_epi e.inv).mp (hz.trans Limits.comp_zero.symm)
  exact exists_refinedJacquet_conjugate_of_induced_map (G r) (D r) hn ε B C I J hI hJ
    A hA τ hτ hτc _ hf'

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
private theorem hasKPWeakCuspidalRank_of_segmentSocle'
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) :
    HasKPWeakCuspidalRank (hn := hn) (hA := hA) Z Δ.val.rank := by
  obtain ⟨Δ, ⟨hbase, hquasi⟩, _⟩ := Δ
  exact hZ.hasKPWeakCuspidalRank hfac Δ hbase hquasi

set_option maxHeartbeats 3500000 in
include hfac hskew hrad hdiag hmap hcochain in
/-- If a product of segment socles along `d'` has a nonzero map to a product of
segment socles along `d`, the concatenation of the segment words of `d` is an
interleaving of the segment words of `d'`. -/
theorem segmentWords_interleave_of_ne_zero_map
    {r : ℕ} (hr : 0 < r) (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω ω' : Subgroup.center (G r).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hP : d.IsSocleProduct ω P) (hP' : d'.IsSocleProduct ω' P')
    (f : P'.obj ⟶ P.obj) (hf : f ≠ 0) :
    IsWordInterleaving d'.segmentWords d.segmentWords.flatten := by
  let _ : TopologicalSpace (G r).Extension := (D r).topology
  let C := d.shape.flatten d.cuspidalRefinement
  let I := BlockShape.leviRootSubsetEquiv r C
  have hI : kpRootShape r I = C := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : I ⊆ BlockShape.leviRootSubsetEquiv r d.shape :=
    leviRootSubsetEquiv_flatten_subset d.shape d.cuspidalRefinement
  have hC : 0 < C.length := CuspidalSupport.length_pos_of_pos _ hr
  have ht := exists_injective_kpLeviInduction_of_isSocleProduct
    (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
    hskew hrad hdiag hmap hcochain hr d I hI hIJ hC ω P hP
  obtain ⟨τ, hτ, hg⟩ := ht
  obtain ⟨hB, π, hπ, mB, A, hAτ, ⟨eP'⟩⟩ | ⟨hempty, _⟩ := hP'
  swap
  · exact False.elim ((d'.length_pos_of_degree_pos hr).ne' hempty)
  have hτc := kpMetaplecticTensor_quasicuspidal
    (hτ := hτ) (hFactors := d.cuspidalFamily_isKPQuasicuspidal)
  have hconj := exists_refinedJacquetConjugate_of_ne_zero_map
    C d'.shape I hI τ A hτ.1 hAτ.1 hτc P P' f hf eP' hg
  let q (i : Fin d'.length) := (d'.segments i).val.rank
  have hq (i : Fin d'.length) : 0 < q i := (d'.segments i).val.rank_pos
  have hπirr (i : Fin d'.length) :
      letI := (D (d'.shape.size i)).topology; (π i).obj.IsIrreducible :=
    IsKPSegmentSocle.isIrreducible (Δ := (d'.segments i).val) (hπ i).choose_spec
  have hπrank (i : Fin d'.length) : HasKPWeakCuspidalRank (hn := hn) (hA := hA) (π i) (q i) :=
    hasKPWeakCuspidalRank_of_segmentSocle' hfac (d'.segments i) (hπ i).choose_spec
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

include hfac in
private theorem isIrreducible_and_hasKPWeakCuspidalRank_of_segmentHead'
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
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
include hfac hskew hrad hdiag hmap hcochain in
/-- If a product of segment heads along `d'` has a nonzero map to a product of
segment heads along `d`, the concatenation of the decreasing words of `d` is
an interleaving of the decreasing words of `d'`. -/
theorem headSegmentWords_interleave_of_ne_zero_map
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    {r : ℕ} (hr : 0 < r) (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω ω' : Subgroup.center (G r).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hP : d.IsCosocleProduct ω P) (hP' : d'.IsCosocleProduct ω' P')
    (f : P'.obj ⟶ P.obj) (hf : f ≠ 0) :
    IsWordInterleaving d'.headSegmentWords d.headSegmentWords.flatten := by
  let _ : TopologicalSpace (G r).Extension := (D r).topology
  let C := d.shape.flatten d.cuspidalRefinement
  let I := BlockShape.leviRootSubsetEquiv r C
  have hI : kpRootShape r I = C := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : I ⊆ BlockShape.leviRootSubsetEquiv r d.shape :=
    leviRootSubsetEquiv_flatten_subset d.shape d.cuspidalRefinement
  have hC : 0 < C.length := CuspidalSupport.length_pos_of_pos _ hr
  have ht := exists_injective_kpLeviInduction_of_isCosocleProduct
    (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
    hrev hskew hrad hdiag hmap hcochain hr d I hI hIJ hC ω P hP
  obtain ⟨τ, hτ, hg⟩ := ht
  obtain ⟨hB, π, hπ, mB, A, hAτ, ⟨eP'⟩⟩ | ⟨hempty, _⟩ := hP'
  swap
  · exact False.elim ((d'.length_pos_of_degree_pos hr).ne' hempty)
  have hτc := kpMetaplecticTensor_quasicuspidal
    (hτ := hτ) (hFactors := d.cuspidalFamilyDown_isKPQuasicuspidal)
  have hconj := exists_refinedJacquetConjugate_of_ne_zero_map
    C d'.shape I hI τ A hτ.1 hAτ.1 hτc P P' f hf eP' hg
  let q (i : Fin d'.length) := (d'.segments i).val.rank
  have hq (i : Fin d'.length) : 0 < q i := (d'.segments i).val.rank_pos
  have hπdata (i : Fin d'.length) :=
    isIrreducible_and_hasKPWeakCuspidalRank_of_segmentHead' hfac hrev (d'.segments i)
      (hπ i).choose_spec
  let letter (p : Σ i : Fin d'.length, Fin (d'.cuspidalRefinement i).length) :=
    (d'.segments p.1).memberWeakClass ((d'.segments p.1).val.length - 1 - p.2)
  have hword : HasKPRefinedJacquetWord (hA := hA) d'.shape d'.cuspidalRefinement A letter := by
    intro α hα m hF ωX X hX φ hφ p
    exact weakClass_eq_memberWeakClass_of_refinedJacquet_head hrev hfac hskew hrad hdiag hmap
      hcochain d' hB π hπ mB ω' A hAτ α hα m hF ωX X hX φ hφ p.1 p.2
  rw [← d.headCuspidalWord_eq_flatten]
  exact isWordInterleaving_of_refinedJacquetConjugate hmap hcochain hr d'.shape C
    hB hC d'.cuspidalRefinement q hq (fun _ _ => rfl) π (fun i => (hπdata i).1)
    (fun i => (hπdata i).2) mB ω' A hAτ
    d.cuspidalFactorsDown d.cuspidalFamilyDown_isIrreducible (hmap _ hr _) ω τ hτ letter hword hconj

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
