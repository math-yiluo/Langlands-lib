import Langlands.Covering.KazhdanPatterson.KPMixedRankMultisegmentHeadWords
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Classification.SupercuspidalSupport

/-! # Cuspidal words of subquotients of products of segment heads

We extend the argument of `KPMixedRankJacquetTransport`, `KPMixedRankMultisegmentWords`
and `KPMixedRankMultisegmentHeadWords` to a subquotient in the second product. -/


noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Combinatorics (IsWordInterleaving)

attribute [local instance] trivialCoefficientAction

universe u

section Jacquet
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 1500000 in
/-- A subquotient embedding into a cuspidal induction detects a nonzero map
from the ambient representation when it too embeds into a cuspidal induction. -/
theorem exists_ne_zero_induction_map_of_subquotient
    (I I' : Finset (Fin (r - 1))) :
    letI := D.topology
    ∀ (A : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (A' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
      A.IsIrreducible → A'.IsIrreducible →
      IsKPStandardCuspidal σ D hn I A → IsKPStandardCuspidal σ D hn I' A' →
    ∀ (Y W : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)),
      Y.IsIrreducible →
      Y.IsSubrepresentation ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj A) →
      Y.IsSubquotient W →
      W.IsSubrepresentation ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I')).obj A') →
      ∃ f : W ⟶ (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj A, f ≠ 0 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro A A' hA hA' hAc hA'c Y W hY hj hi hk
  obtain ⟨j, hj⟩ := hj
  obtain ⟨S, i, q₀, hi, hq₀⟩ := SmoothRep.isSubquotient_iff_exists.mp hi
  obtain ⟨k, hk⟩ := hk
  let _ : Y.representation.IsIrreducible := hY
  let _ : Nontrivial Y := CuspidalSupport.nontrivial_of_isIrreducible Y.representation
  have hj0 : j ≠ 0 := fun h => hom_ne_zero_of_injective j hj
    (congrArg (fun f => SmoothRep.hom f) h)
  let hI := Finset.subset_univ I
  let Jac := kpLeviJacquet.{u, u} σ D hn hI
  let geo := kpLeviParabolicGeometry F r n σ D hn
  let _ : (kpLeviInduction.{u, u} σ D hn hI).PreservesZeroMorphisms :=
    RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners _
      (kpLeviInduction_mapsShortExactIntertwiners σ D hn hI (geo.2.2.1 I _ hI))
  let adj := kpLeviFirstAdjunction σ D hn hI
  let p := (adj.homEquiv S A).symm (q₀ ≫ j)
  have hp : p ≠ 0 := by
    intro hp0
    apply hj0
    have h := (adj.homEquiv S A).apply_symm_apply (q₀ ≫ j)
    change adj.homEquiv S A p = q₀ ≫ j at h
    rw [hp0, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero] at h
    apply SmoothRep.hom_ext'
    ext y
    obtain ⟨x, rfl⟩ := hq₀ y
    exact DFunLike.congr_fun (congrArg (fun f => SmoothRep.hom f) h.symm) x
  have hfin : (Jac.obj W).HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective (Jac.map k)
      (ExactSmoothTransport.map_injective _ (kpLeviJacquet_mapsShortExactIntertwiners σ D hn
        hI (geo.2.1 I _ hI)) k hk)
      (kpLeviJacquet_kpLeviInduction_hasFiniteLength σ D hn (Finset.subset_univ I') hI A' hA' hA'c)
  obtain ⟨q, hq⟩ := exists_surjective_kpLeviJacquet_of_injective σ D hn I i hi A hA hAc p hp hfin
  let _ : A.representation.IsIrreducible := hA
  obtain ⟨f, x, hx⟩ := exists_kpLeviInduction_hom_ne_zero_of_surjective σ D hn
    kpLeviParabolicGeometry hI W A (CuspidalSupport.nontrivial_of_isIrreducible A.representation) q hq
  exact ⟨f, fun h => hx (by rw [h]; rfl)⟩

end Jacquet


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

/-- An irreducible embedded in the first genuine representation occurs as
a subquotient of the second. -/
def KPGenuineSmoothRep.HasSocleSubquotient
    {r : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {T : TopologicalSpace σ.Extension}
    (P P' : KPGenuineSmoothRep.{u, u} σ T ε) : Prop :=
  letI := T
  ∃ Y : KPGenuineSmoothRep.{u, u} σ T ε,
    Y.obj.IsIrreducible ∧ Y.obj.IsSubrepresentation P.obj ∧ Y.obj.IsSubquotient P'.obj

set_option maxHeartbeats 2500000 in
/-- Transfer the cuspidal data from a socle constituent to a product
containing that constituent as a subquotient. -/
theorem exists_refinedJacquetConjugate_of_socle_subquotient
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
    (hcommon : P.HasSocleSubquotient P')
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

  obtain ⟨g, hg⟩ := hP
  have h1 : Yk.IsSubrepresentation
      ((kpLeviInduction.{u, u} (G r) (D r) hn (Finset.subset_univ I)).obj τI) :=
    ⟨(SmoothRep.pullbackFunctor k).map j ≫ g, hg.comp hj⟩
  have h2 : Yk.IsSubquotient Pk' := hYP'.pullback k
  note_term hex := exists_ne_zero_induction_map_of_subquotient (G r) (D r) hn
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
private theorem headFactorRank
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
/-- A socle constituent of a product of segment heads occurring anywhere in
another such product forces its word to be an interleaving of the latter's words. -/
theorem headSegmentWords_interleave_of_socle_subquotient
    {r : ℕ} (hr : 0 < r) (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω ω' : Subgroup.center (G r).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hP : d.IsCosocleProduct ω P) (hP' : d'.IsCosocleProduct ω' P')
    (hcommon : P.HasSocleSubquotient P') :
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
  have hconj := exists_refinedJacquetConjugate_of_socle_subquotient
    C C' d'.shape I I' hI hI' τ τ' A hτ.1 hτ'.1 hAτ.1
    hτc hτ'c P P' hcommon eP' hg hg'
  let q (i : Fin d'.length) := (d'.segments i).val.rank
  have hq (i : Fin d'.length) : 0 < q i := (d'.segments i).val.rank_pos
  have hπdata (i : Fin d'.length) :=
    headFactorRank hrev hfac (d'.segments i) (hπ i).choose_spec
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
