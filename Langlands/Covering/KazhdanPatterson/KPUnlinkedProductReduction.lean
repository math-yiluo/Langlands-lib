import Langlands.Covering.KazhdanPatterson.KPIrreducibleProductCommutationProof
import Langlands.Covering.KazhdanPatterson.KPJacquetInductionSupportCriterionProof
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductIndependence
import Langlands.Covering.KazhdanPatterson.KPMultisegmentUnlinkedReduction
import Langlands.Covering.KazhdanPatterson.KPProductAssociativityProof
import Langlands.Covering.KazhdanPatterson.KPUnlinkedProductIrreducibilityStatement

/-! # The singleton-class case of the unlinked-product statement -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- In the Hilbert-pairing Steinberg family, a product of the socles or cosocles of
singleton segments from one weak cuspidal class is irreducible. -/
def KPSingletonClassProductIrreducibilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
      KPSegmentRepresentationChoice.HasIrreducibleSingletonClassProducts
        (KPCuspidalSegment.IsSocleRepresentation
          (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)) ∧
      KPSegmentRepresentationChoice.HasIrreducibleSingletonClassProducts
        (KPCuspidalSegment.IsHeadRepresentation
          (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε))

/-- The all-length unlinked-product statement includes the singleton-class case. -/
theorem kpSingletonClassProductIrreducibility_of_unlinked
    (h : KPUnlinkedProductIrreducibilityStatement.{u}) :
    KPSingletonClassProductIrreducibilityStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ
  dsimp only
  intro D ε
  have hUnique : KPReducibilityExponentUnique hn hA
      (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε := fun {s} =>
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε (r := s)
  constructor
  · intro r d χ ω P hOnly hP
    exact h F n hζ hn hA H hH c hc ψ hψ D ε r d (hOnly.isPairwiseWeaklyUnlinked hUnique) ω P
      (Or.inl ((d.isSocleProduct_iff_isProductOf ω P).mpr hP))
  · intro r d χ ω P hOnly hP
    exact h F n hζ hn hA H hH c hc ψ hψ D ε r d (hOnly.isPairwiseWeaklyUnlinked hUnique) ω P
      (Or.inr ((d.isCosocleProduct_iff_isProductOf ω P).mpr hP))

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "K₀" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "SocleChoice" => KPCuspidalSegment.IsSocleRepresentation
  (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D) (ε := ε)
local notation "HeadChoice" => KPCuspidalSegment.IsHeadRepresentation
  (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D) (ε := ε)

include hH hψ in
private theorem unlinkedProducts_irreducible_of_singletonClass_hilbertFamily
    {R : KPSegmentRepresentationChoice hn hA K₀ H c D ε} (hR : R.IsCoherent)
    (hpair : R.HasIrreducibleUnlinkedPairs)
    (hSupport : ∀ Δ π, R Δ π →
      IsKPWeakCuspidalSupport hn hA K₀ H c D ε π Δ.weakSupportMultiset)
    {e : KPSegmentEndpoint} (hSplit : KPProductCalculus hn hA K₀ H c D ε → e.HasSplitMaps R)
    (hPure : R.HasIrreducibleSingletonClassProducts) (r : ℕ) :
    R.HasIrreducibleUnlinkedProductsAt r := by
  have hcalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct
    F n hζ hn hA H hH c hc ψ hψ D ε
  have hcomm := kpProductCommutationProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
    kpIrreducibleProductCommutation
  have hUnique : KPReducibilityExponentUnique hn hA K₀ H c D ε := fun {s} =>
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε (r := s)
  have hsupport := kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion
    F n hζ hn hA H hH c hc ψ hψ D ε
  exact KPSegmentRepresentationChoice.hasIrreducibleUnlinkedProductsAt_of_singleton_class
    hR hpair hcalc hcomm (kpWeakLinkOrientation_of_unique hUnique) hUnique hcalc.criterion hsupport
    hSupport (hSplit hcalc) hPure r

omit [NeZero n] in
private theorem socleChoice_support_hilbertFamily
    (Δ : KPCuspidalSegment.{u, u} hn hA K₀ H c D ε) (X)
    (hX : SocleChoice Δ X) :
    IsKPWeakCuspidalSupport hn hA K₀ H c D ε X Δ.weakSupportMultiset := by
  obtain ⟨ω, hZ⟩ := hX
  exact IsKPSegmentSocle.has_weakCuspidalSupport (K := K₀) Δ hZ

include hH hψ in
private theorem headChoice_support_hilbertFamily
    (Δ : KPCuspidalSegment.{u, u} hn hA K₀ H c D ε) (X)
    (hX : HeadChoice Δ X) :
    IsKPWeakCuspidalSupport hn hA K₀ H c D ε X Δ.weakSupportMultiset := by
  obtain ⟨ω, hL⟩ := hX
  have hfac : KPTensorFactorsFor hn hA K₀ H c D ε := fun {s} =>
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε (r := s)
  exact IsKPSegmentHead.has_weakCuspidalSupport hζ H hH hn hA c hc ψ hψ D ε hfac Δ hL

include hH hψ in
private theorem socleProduct_irreducible_of_twoSegment_and_singletonClass
    (hTwo : KPTwoSegmentProductStatement.{u})
    (hPure : KPSegmentRepresentationChoice.HasIrreducibleSingletonClassProducts SocleChoice) (r : ℕ) :
    KPSegmentRepresentationChoice.HasIrreducibleUnlinkedProductsAt SocleChoice r := by
  have hR := isCoherent_isSocleRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hpair := hasIrreducibleUnlinkedPairs_socle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hTwo
  exact unlinkedProducts_irreducible_of_singletonClass_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
    (R := SocleChoice) hR hpair (socleChoice_support_hilbertFamily H hn hA c hc ψ D ε) (e := .first)
    (fun hcalc => KPSegmentEndpoint.hasSplitMaps_first hcalc
      (kpSegmentSocleReversedHeadFor hζ H hH hn hA c hc ψ hψ D ε)) hPure r

include hH hψ in
private theorem cosocleProduct_irreducible_of_twoSegment_and_singletonClass
    (hTwo : KPTwoSegmentProductStatement.{u})
    (hPure : KPSegmentRepresentationChoice.HasIrreducibleSingletonClassProducts HeadChoice) (r : ℕ) :
    KPSegmentRepresentationChoice.HasIrreducibleUnlinkedProductsAt HeadChoice r := by
  have hR := isCoherent_isHeadRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hpair := hasIrreducibleUnlinkedPairs_head_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hTwo
  exact unlinkedProducts_irreducible_of_singletonClass_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
    (R := HeadChoice) hR hpair (headChoice_support_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε)
    (e := .last)
    (fun hcalc => KPSegmentEndpoint.hasSplitMaps_last hcalc
      (kpSegmentHeadReversedSocleFor hζ H hH hn hA c hc ψ hψ D ε)) hPure r

end Family

/-- The published-family unlinked-product statement follows from the two-segment
statement and irreducibility for singleton segments in a common weak class. -/
theorem kpUnlinkedProductIrreducibility_of_twoSegment_and_singletonClass
    (hTwo : KPTwoSegmentProductStatement.{u})
    (hPure : KPSingletonClassProductIrreducibilityStatement.{u}) :
    KPUnlinkedProductIrreducibilityStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ
  dsimp only
  intro D ε r d hUn ω P hP
  obtain ⟨hPureSocle, hPureHead⟩ := hPure F n hζ hn hA H hH c hc ψ hψ D ε
  rcases hP with hP | hP
  · exact socleProduct_irreducible_of_twoSegment_and_singletonClass
      hζ H hH hn hA c hc ψ hψ D ε hTwo hPureSocle r d ω P hUn
      ((d.isSocleProduct_iff_isProductOf ω P).mp hP)
  · exact cosocleProduct_irreducible_of_twoSegment_and_singletonClass
      hζ H hH hn hA c hc ψ hψ D ε hTwo hPureHead r d ω P hUn
      ((d.isCosocleProduct_iff_isProductOf ω P).mp hP)

end Langlands.KazhdanPatterson
