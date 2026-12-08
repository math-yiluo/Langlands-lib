import Langlands.Covering.KazhdanPatterson.KPMixedRankMultisegmentWords
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordUniqueness
import Langlands.Covering.KazhdanPatterson.KPMultisegmentEnumerationClause
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductExistence
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCoarseCompatibility
import Langlands.Covering.KazhdanPatterson.KPMultisegmentRealizationCriteria

/-! # Uniqueness of Zelevinsky multisegments -/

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

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Having a common irreducible subrepresentation is symmetric. -/
theorem KPGenuineSmoothRep.HasCommonIrreducibleSubrepresentation.symm
    {r : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {T : TopologicalSpace σ.Extension}
    {P P' : KPGenuineSmoothRep.{u, u} σ T ε}
    (h : P.HasCommonIrreducibleSubrepresentation P') :
    P'.HasCommonIrreducibleSubrepresentation P := by
  obtain ⟨X, hX, hXP, hXP'⟩ := h
  exact ⟨X, hX, hXP', hXP⟩

/-- `X` embeds into a product of segment socles at `ω` for some allowed
enumeration of `d.multisegment` whose segment words decrease lexicographically
in the order attached to `a`. -/
def KPMultisegmentOrdering.HasWordSortedSocleProductEmbedding
    {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (a : Fˣ) (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε) : Prop :=
  letI := (D r).topology
  ∃ e : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r,
    e.multisegment = d.multisegment ∧ e.IsPrecedenceOrdered ∧ e.IsWordSorted a ∧
      ∃ P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε,
        e.IsSocleProduct ω P ∧ X.obj.IsSubrepresentation P.obj

set_option maxHeartbeats 2500000 in
/-- Two products of word-sorted segment socles with a common irreducible
subrepresentation have equal segment word families. -/
theorem KPMultisegmentOrdering.segmentWords_eq_of_common_subrepresentation
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (G k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (hr : 0 < r) (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (hs : d.IsWordSorted a) (hs' : d'.IsWordSorted a)
    (ω ω' : Subgroup.center (G r).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hP : d.IsSocleProduct ω P) (hP' : d'.IsSocleProduct ω' P')
    (hcommon : P.HasCommonIrreducibleSubrepresentation P') :
    d.segmentWords = d'.segmentWords := by
  have h₁ := segmentWords_interleave_of_common_subrepresentation hfac hskew hrad hdiag
    hmap hcochain hr d d' ω ω' P P' hP hP' hcommon
  have h₂ := segmentWords_interleave_of_common_subrepresentation hfac hskew hrad hdiag
    hmap hcochain hr d' d ω' ω P' P hP' hP hcommon.symm
  let := KPWeakClass.linearOrder (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε) a
  have hinc (e : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
      ∀ v ∈ e.segmentWords, v.Pairwise (· < ·) := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (e.segments i).weakWord_pairwise_lt a ha
  exact eq_of_mutual_interleavings hs hs' d.nil_not_mem_segmentWords
    d'.nil_not_mem_segmentWords (hinc d) (hinc d') h₂ h₁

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

set_option maxHeartbeats 3000000 in
include hH hψ in
/-- A Zelevinsky socle embeds in the product of segment socles for an allowed
enumeration sorted by segment words. -/
theorem KPMultisegmentOrdering.hasWordSortedSocleProductEmbedding_of_isZelevinskySocle
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u}) (htwo : KPTwoSegmentProductStatement.{u})
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (hr : 0 < r) (d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε) (hX : d.IsZelevinskySocle ω X) :
    d.HasWordSortedSocleProductEmbedding a ω X := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  obtain ⟨hallowed, Q, hQ, hsoc⟩ := hX
  obtain ⟨d', hm, hallowed', hsorted⟩ := d.exists_isWordSorted hExp a ha
  have hcompat : d.IsCompatible ω :=
    KPMultisegmentOrdering.IsSocleProduct.isCompatible
      (kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ)
      (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
      (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hQ
  have hweak : d.multisegment.IsWeaklyEquivalent d'.multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr (by rw [hm])
  have hcompat' : d'.IsCompatible ω :=
    (KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily hζ H hH hn hA c hc
      ψ hψ D ε hr d d' hweak ω).mp hcompat
  obtain ⟨P, hP⟩ := KPMultisegmentOrdering.exists_socleProduct_hilbertFamily hζ H hH hn hA c hc
    ψ hψ D ε hS hr d' ω hcompat'
  have hsame : d.multisegment.SameSegments d'.multisegment := by
    unfold KPMultisegment.SameSegments
    rw [hm]
  obtain ⟨e⟩ := (KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements
    hζ H hH hn hA c hc ψ hψ D ε hassoc hone hcomm htwo d d' ω hallowed hallowed' hsame).1
      Q P hQ hP
  obtain ⟨_, j, hj, -⟩ := hsoc
  let e' := (ObjectProperty.ι _).mapIso e
  exact ⟨d', hm, hallowed', hsorted, P, hP, SmoothRep.ofHom j ≫ e'.hom,
    (SmoothRep.hom_hom_injective e').comp hj⟩

set_option maxHeartbeats 3000000 in
include hH hψ in
/-- Isomorphic positive-rank Zelevinsky socles in the Hilbert-pairing family
have weakly equivalent multisegments. -/
theorem kpZelevinskySocleDeterminesWeakClass_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u}) (htwo : KPTwoSegmentProductStatement.{u})
    {r : ℕ} (hr : 0 < r) :
    KPRealizationDeterminesWeakClass
      (fun d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r => d.IsZelevinskySocle) := by
  intro d d' ω ω' X X' hX hX' he
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  obtain ⟨e⟩ := he
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  have hπ : X.obj.IsIrreducible := by
    obtain ⟨_, _, _, hsoc⟩ := hX
    exact hsoc.1
  have hs := d.hasWordSortedSocleProductEmbedding_of_isZelevinskySocle hζ H hH hn hA c hc
    ψ hψ D ε hS hassoc hone hcomm htwo a ha hr ω X hX
  have hs' := d'.hasWordSortedSocleProductEmbedding_of_isZelevinskySocle hζ H hH hn hA c hc
    ψ hψ D ε hS hassoc hone hcomm htwo a ha hr ω' X' hX'
  obtain ⟨ds, hm, -, hs, P, hP, hXP⟩ := hs
  obtain ⟨ds', hm', -, hs', P', hP', j', hj'⟩ := hs'
  let e' := (ObjectProperty.ι _).mapIso e
  have hcommon : P.HasCommonIrreducibleSubrepresentation P' :=
    ⟨X, hπ, hXP, e'.hom ≫ j', hj'.comp (SmoothRep.hom_hom_injective e')⟩
  have hw := ds.segmentWords_eq_of_common_subrepresentation (hn := hn) (hA := hA)
    (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε)
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε) (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)
    (fun s hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C)
    (fun _ _ _ _ => rfl) a ha hr ds' hs hs' ω ω' P P' hP hP' hcommon
  have hl := ds.map_weakLabel_eq_of_segmentWords_eq ds' hw
  rw [hm, hm'] at hl
  exact (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq
    (kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε) _ _).mpr hl

end HilbertFamily

end Langlands.KazhdanPatterson
