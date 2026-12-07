import Langlands.Covering.KazhdanPatterson.KPMultisegmentWeakInvariance
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDeterminantTwist
import Langlands.Covering.KazhdanPatterson.KPMultisegmentRankZero
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductCentralCharacter

/-! # The isomorphism and weak-class criteria for realizations of multisegments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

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

/-- A realization predicate `R` (such as `IsZelevinskySocle` or `IsLanglandsHead`) determines
the weak class of the multisegment: whenever `X` realizes `R` along an ordering `d` at a central
character `ω`, `X'` realizes `R` along `d'` at `ω'`, and `X ≅ X'`, the multisegments of `d`
and `d'` are weakly equivalent. -/
def KPRealizationDeterminesWeakClass {r : ℕ}
    (R : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r →
      (Subgroup.center ((K r).pointwiseMul
        (_root_.Langlands.KazhdanPatterson.determinantTwist H c)).Extension →* ℂˣ) →
      KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul
        (_root_.Langlands.KazhdanPatterson.determinantTwist H c)) (D r).topology ε → Prop) :
    Prop :=
  ∀ (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω ω' : Subgroup.center ((K r).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c)).Extension →* ℂˣ)
    (X X' : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c)) (D r).topology ε),
    R d ω X → R d' ω' X' → (letI := (D r).topology; Nonempty (X ≅ X')) →
      d.multisegment.IsWeaklyEquivalent d'.multisegment

end General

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
/-- **Weakly equivalent multisegments give weakly equivalent Zelevinsky realizations.** For the
Hilbert-pairing family, under the segment socle and cosocle theorem and the statements used for
enumeration independence, let `X` realize `Z(m)_ω` along `d` and `X'` realize `Z(m')_ω'` along
`d'`. If `m` and `m'` are weakly equivalent, then `X` and `X'` are weakly equivalent. -/
theorem KPMultisegmentOrdering.isKPWeaklyEquivalent_of_isZelevinskySocle_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    {r : ℕ} (d d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (ω ω' : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X X' : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε)
    (hX : d.IsZelevinskySocle ω X) (hX' : d'.IsZelevinskySocle ω' X')
    (hm : d.multisegment.IsWeaklyEquivalent d'.multisegment) :
    letI := (D r).topology
    IsKPWeaklyEquivalent (inl (Gₕ r)) (projection (Gₕ r)) (D r).continuous_projection
      (projection_inl (Gₕ r)) n hn ε X X' := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    obtain ⟨-, -, -, -, -, -, hZ, -⟩ := kpMultisegmentClassificationAtRank_zero Kₕ H c ε hn hA D
    exact ((hZ.1 d d' ω ω' X X' hX hX').2).mpr hm
  · have hcmp {s : ℕ} (hs : 0 < s) (B : GeneralLinear.BlockShape s) :=
      kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
    obtain ⟨-, Q, hQ, -⟩ := id hX
    obtain ⟨-, Q', hQ', -⟩ := id hX'
    have hω : d.IsCompatible ω :=
      KPMultisegmentOrdering.IsSocleProduct.isCompatible hcmp
        (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
        (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hQ
    have hω' : d'.IsCompatible ω' :=
      KPMultisegmentOrdering.IsSocleProduct.isCompatible hcmp
        (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
        (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hQ'
    obtain ⟨χ, hχ, hχω⟩ := KPMultisegmentOrdering.exists_detTwist_of_weakEquivalence_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hr d d' hm hω hω'
    have hT := KPMultisegmentOrdering.IsZelevinskySocle.detTwist χ hχ d hX
    subst hχω
    obtain ⟨e⟩ :=
      KPMultisegmentOrdering.nonempty_iso_of_isZelevinskySocle_of_isWeaklyEquivalent_hilbertFamily
        hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo d d' _ _ X' hT hX' hm
    exact ⟨χ, hχ, ⟨e⟩⟩

include hH hψ in
/-- **Weakly equivalent multisegments give weakly equivalent Langlands realizations.** For the
Hilbert-pairing family, under the segment socle and cosocle theorem and the statements used for
enumeration independence, let `X` realize `L(m)_ω` along `d` and `X'` realize `L(m')_ω'` along
`d'`. If `m` and `m'` are weakly equivalent, then `X` and `X'` are weakly equivalent. -/
theorem KPMultisegmentOrdering.isKPWeaklyEquivalent_of_isLanglandsHead_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    {r : ℕ} (d d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (ω ω' : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X X' : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε)
    (hX : d.IsLanglandsHead ω X) (hX' : d'.IsLanglandsHead ω' X')
    (hm : d.multisegment.IsWeaklyEquivalent d'.multisegment) :
    letI := (D r).topology
    IsKPWeaklyEquivalent (inl (Gₕ r)) (projection (Gₕ r)) (D r).continuous_projection
      (projection_inl (Gₕ r)) n hn ε X X' := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    obtain ⟨-, -, -, -, -, -, -, hL⟩ := kpMultisegmentClassificationAtRank_zero Kₕ H c ε hn hA D
    exact ((hL.1 d d' ω ω' X X' hX hX').2).mpr hm
  · have hcmp {s : ℕ} (hs : 0 < s) (B : GeneralLinear.BlockShape s) :=
      kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
    obtain ⟨-, Q, hQ, -⟩ := id hX
    obtain ⟨-, Q', hQ', -⟩ := id hX'
    have hω : d.IsCompatible ω :=
      KPMultisegmentOrdering.IsCosocleProduct.isCompatible hcmp
        (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
        (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hQ
    have hω' : d'.IsCompatible ω' :=
      KPMultisegmentOrdering.IsCosocleProduct.isCompatible hcmp
        (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
        (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hQ'
    obtain ⟨χ, hχ, hχω⟩ := KPMultisegmentOrdering.exists_detTwist_of_weakEquivalence_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hr d d' hm hω hω'
    have hT := KPMultisegmentOrdering.IsLanglandsHead.detTwist χ hχ d hX
    subst hχω
    obtain ⟨e⟩ :=
      KPMultisegmentOrdering.nonempty_iso_of_isLanglandsHead_of_isWeaklyEquivalent_hilbertFamily
        hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo d d' _ _ X' hT hX' hm
    exact ⟨χ, hχ, ⟨e⟩⟩

include hH hψ in
/-- **The criteria of Theorem 7.5 for `Z(m)_ω`, given that realizations determine weak classes.**
For the Hilbert-pairing family, under the segment socle and cosocle theorem and the statements used
for enumeration independence, assume that isomorphic realizations along `IsZelevinskySocle` have
weakly equivalent multisegments. If `X` realizes `Z(m)_ω` along `d` and `X'` realizes `Z(m')_ω'`
along `d'`, then `X ≅ X'` exactly when the multisegments are weakly equivalent and `ω = ω'`, and `X`
and `X'` are weakly equivalent exactly when the multisegments are. -/
theorem KPMultisegmentOrdering.isZelevinskySocle_criteria_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    {r : ℕ}
    (huniq : KPRealizationDeterminesWeakClass
      (fun d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r => d.IsZelevinskySocle))
    (d d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (ω ω' : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X X' : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε)
    (hX : d.IsZelevinskySocle ω X) (hX' : d'.IsZelevinskySocle ω' X') :
    letI := (D r).topology
    (Nonempty (X ≅ X') ↔ d.multisegment.IsWeaklyEquivalent d'.multisegment ∧ ω = ω') ∧
    (IsKPWeaklyEquivalent (inl (Gₕ r)) (projection (Gₕ r)) (D r).continuous_projection
      (projection_inl (Gₕ r)) n hn ε X X' ↔ d.multisegment.IsWeaklyEquivalent d'.multisegment) := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  refine ⟨⟨fun hi => ⟨huniq d d' ω ω' X X' hX hX' hi, hX.centralCharacter_eq_of_iso hX' hi⟩, ?_⟩,
    ⟨?_, KPMultisegmentOrdering.isKPWeaklyEquivalent_of_isZelevinskySocle_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo d d' ω ω' X X' hX hX'⟩⟩
  · rintro ⟨hm, rfl⟩
    exact KPMultisegmentOrdering.nonempty_iso_of_isZelevinskySocle_of_isWeaklyEquivalent_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo d d' ω X X' hX hX' hm
  · rintro ⟨χ, hχ, hi⟩
    exact huniq d d' _ ω' _ X' (KPMultisegmentOrdering.IsZelevinskySocle.detTwist χ hχ d hX) hX' hi

include hH hψ in
/-- **The criteria of Theorem 7.5 for `L(m)_ω`, given that realizations determine weak classes.**
For the Hilbert-pairing family, under the segment socle and cosocle theorem and the statements used
for enumeration independence, assume that isomorphic realizations along `IsLanglandsHead` have
weakly equivalent multisegments. If `X` realizes `L(m)_ω` along `d` and `X'` realizes `L(m')_ω'`
along `d'`, then `X ≅ X'` exactly when the multisegments are weakly equivalent and `ω = ω'`, and `X`
and `X'` are weakly equivalent exactly when the multisegments are. -/
theorem KPMultisegmentOrdering.isLanglandsHead_criteria_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    {r : ℕ}
    (huniq : KPRealizationDeterminesWeakClass
      (fun d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r => d.IsLanglandsHead))
    (d d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (ω ω' : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X X' : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε)
    (hX : d.IsLanglandsHead ω X) (hX' : d'.IsLanglandsHead ω' X') :
    letI := (D r).topology
    (Nonempty (X ≅ X') ↔ d.multisegment.IsWeaklyEquivalent d'.multisegment ∧ ω = ω') ∧
    (IsKPWeaklyEquivalent (inl (Gₕ r)) (projection (Gₕ r)) (D r).continuous_projection
      (projection_inl (Gₕ r)) n hn ε X X' ↔ d.multisegment.IsWeaklyEquivalent d'.multisegment) := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  refine ⟨⟨fun hi => ⟨huniq d d' ω ω' X X' hX hX' hi, hX.centralCharacter_eq_of_iso hX' hi⟩, ?_⟩,
    ⟨?_, KPMultisegmentOrdering.isKPWeaklyEquivalent_of_isLanglandsHead_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo d d' ω ω' X X' hX hX'⟩⟩
  · rintro ⟨hm, rfl⟩
    exact KPMultisegmentOrdering.nonempty_iso_of_isLanglandsHead_of_isWeaklyEquivalent_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo d d' ω X X' hX hX' hm
  · rintro ⟨χ, hχ, hi⟩
    exact huniq d d' _ ω' _ X' (KPMultisegmentOrdering.IsLanglandsHead.detTwist χ hχ d hX) hX' hi

end Langlands.KazhdanPatterson
