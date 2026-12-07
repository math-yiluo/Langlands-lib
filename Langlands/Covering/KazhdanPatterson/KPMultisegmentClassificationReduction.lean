import Langlands.Covering.KazhdanPatterson.KPMultisegmentRealizationCriteria
import Langlands.Covering.KazhdanPatterson.KPMultisegmentClassificationStatement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCentralCharacters

/-! # Reduction of the multisegment classification to its remaining assertions -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData
    (projection ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- A realization predicate `R` exhausts the genuine irreducibles of rank `r`: every irreducible
genuine representation `X` with central character `ω` satisfies `R d ω X` for some ordering `d`
compatible with `ω`. -/
def KPRealizationExhausts {r : ℕ}
    (R : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r →
      (Subgroup.center ((K r).pointwiseMul
        (_root_.Langlands.KazhdanPatterson.determinantTwist H c)).Extension →* ℂˣ) →
      KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul
        (_root_.Langlands.KazhdanPatterson.determinantTwist H c)) (D r).topology ε → Prop) :
    Prop :=
  ∀ (X : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c)) (D r).topology ε)
    (ω : Subgroup.center ((K r).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c)).Extension →* ℂˣ),
    (letI := (D r).topology; X.obj.IsIrreducible) →
    (letI := (D r).topology
     HasScalarCharacter X.obj.representation (Subgroup.center ((K r).pointwiseMul
       (_root_.Langlands.KazhdanPatterson.determinantTwist H c)).Extension).subtype ω) →
    ∃ d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r, d.IsCompatible ω ∧ R d ω X

end General

/-- The assertions of `KPMultisegmentClassificationAtRank` in rank `r` that the reduction
`kpMultisegmentClassificationAtRank_hilbertFamily_of_remainder` takes as hypotheses: the
distinguished constituents of the ordered products exist with multiplicity one, isomorphic
realizations of `Z(m)_ω` or of `L(m)_ω` have weakly equivalent multisegments, and these
realizations exhaust the genuine irreducibles. -/
def KPMultisegmentClassificationRemainderAtRank
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ) : Prop :=
  let G := fun s : ℕ => (K s).pointwiseMul (determinantTwist H c)
  let Order := KPMultisegmentOrdering.{u, u} hn hA K H c D ε r
  let Rep := KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε
  let Character := Subgroup.center (G r).Extension →* ℂˣ
  let HasCharacter (X : Rep) (ω : Character) : Prop :=
    letI := (D r).topology
    HasScalarCharacter X.obj.representation (Subgroup.center (G r).Extension).subtype ω
  (∀ (d : Order) (ω : Character), d.IsPrecedenceOrdered →
    (∀ P : Rep, d.IsSocleProduct ω P →
      letI := (D r).topology
      ∃ Z : Rep, IsIrreducibleSocle P.obj.representation Z.obj.representation ∧
        HasJordanHolderMultiplicity P.obj.obj Z.obj.obj 1 ∧ HasCharacter Z ω) ∧
    (∀ Q : Rep, d.IsCosocleProduct ω Q →
      letI := (D r).topology
      ∃ L : Rep, IsIrreducibleHead Q.obj.representation L.obj.representation ∧
        HasJordanHolderMultiplicity Q.obj.obj L.obj.obj 1 ∧ HasCharacter L ω)) ∧
  KPRealizationDeterminesWeakClass (fun d : Order => d.IsZelevinskySocle) ∧
  KPRealizationDeterminesWeakClass (fun d : Order => d.IsLanglandsHead) ∧
  KPRealizationExhausts (fun d : Order => d.IsZelevinskySocle) ∧
  KPRealizationExhausts (fun d : Order => d.IsLanglandsHead)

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

include hH hψ in
/-- **Reduction of Theorem 7.5 in rank `r`.** For the Hilbert-pairing family, the segment socle
and cosocle theorem, the four statements used for enumeration independence and, in positive rank,
the remaining assertions `KPMultisegmentClassificationRemainderAtRank` give every clause of
`KPMultisegmentClassificationAtRank` in rank `r`. -/
theorem kpMultisegmentClassificationAtRank_hilbertFamily_of_remainder
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u}) (r : ℕ)
    (hrem : 0 < r → KPMultisegmentClassificationRemainderAtRank hn hA Kₕ H c D ε r) :
    KPMultisegmentClassificationAtRank hn hA Kₕ H c D ε r := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact kpMultisegmentClassificationAtRank_zero Kₕ H c ε hn hA D
  obtain ⟨hcons, huZ, huL, heZ, heL⟩ := hrem hr
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  unfold KPMultisegmentClassificationAtRank
  refine ⟨fun d => KPMultisegmentOrdering.exists_isCompatible_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hr d,
    fun d d' ω h => KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hr d d' h ω,
    fun d ω _ hω => ⟨KPMultisegmentOrdering.exists_socleProduct_hilbertFamily
        hζ H hH hn hA c hc ψ hψ D ε hS hr d ω hω,
      KPMultisegmentOrdering.exists_cosocleProduct_hilbertFamily
        hζ H hH hn hA c hc ψ hψ D ε hS hr d ω hω⟩,
    fun d d' ω hd hd' hsame =>
      KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements
        hζ H hH hn hA c hc ψ hψ D ε hassoc hone hcomm htwo d d' ω hd hd' hsame,
    hcons,
    fun X hX => by
      obtain ⟨ω, hω⟩ := exists_centralCharacter_of_irreducible_genuine (K := Kₕ) (H := H)
        (c := c) (D := D) (ε := ε) (r := r) X hX
      exact ⟨ω, hω⟩,
    ⟨fun d d' ω ω' X X' hX hX' =>
      KPMultisegmentOrdering.isZelevinskySocle_criteria_hilbertFamily
        hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo huZ d d' ω ω' X X' hX hX', heZ⟩,
    ⟨fun d d' ω ω' X X' hX hX' =>
      KPMultisegmentOrdering.isLanglandsHead_criteria_hilbertFamily
        hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo huL d d' ω ω' X X' hX hX', heL⟩⟩

end HilbertFamily

/-- **Reduction of Theorem 7.5.** The classification statement
`KPMultisegmentClassificationStatement` follows from the segment socle and cosocle theorem, the
four statements used for enumeration independence and, for every member of the Hilbert-pairing
family and every positive rank `r`, the remaining assertions
`KPMultisegmentClassificationRemainderAtRank`. -/
theorem kpMultisegmentClassificationStatement_of_remainder
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    (hrem : ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
      (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
      (H : Fˣ →* Fˣ →* rootsOfUnity n F),
      (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
      ∀ (c : ℤ)
        (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
        (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
      (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
      ∀ (D : ∀ s, LocalSplitData (projection
          ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
        (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ), 0 < r →
      KPMultisegmentClassificationRemainderAtRank hn hA
        (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε r) :
    KPMultisegmentClassificationStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε Ordering
  exact ⟨fun m => KPMultisegment.exists_precedenceOrdered_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε m,
    fun r => kpMultisegmentClassificationAtRank_hilbertFamily_of_remainder
      hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo r
      (hrem F n hζ hn hA H hH c hc ψ hψ D ε r)⟩

end Langlands.KazhdanPatterson
