import Langlands.Covering.KazhdanPatterson.KPMultisegmentEnumerationIndependence
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductExistence
import Langlands.Covering.KazhdanPatterson.KPSegmentPresentation
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadProof
import Langlands.Covering.KazhdanPatterson.KPProductAssociativityStatement
import Langlands.Covering.KazhdanPatterson.KPIrreducibleProductCommutationStatement
import Langlands.Covering.KazhdanPatterson.KPTwoSegmentProductStatement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentRankZero
import Langlands.Tactic.KernelApplication

/-! # Independence of the ordered segment products from the enumeration -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

omit [NeZero n] in
/-- Transport along an equality of ranks agrees with a heterogeneous equality. -/
private theorem ndrec_eq_of_heq {P : ℕ → Type*} {a b : ℕ} (h : a = b) {x : P a} {y : P b}
    (hxy : HEq x y) : Eq.ndrec (motive := P) x h = y := by
  subst h
  exact eq_of_heq hxy

/-- A representation `Z(Δ)` of a cuspidal segment is a representation `Z(Γ)` of every
cuspidal segment `Γ` with the same support. -/
theorem KPCuspidalSegment.IsSocleRepresentation.of_support_eq
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hs : Δ.val.support = Γ.val.support)
    {X : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε}
    {Y : KPGenuineSmoothRep.{u, u} (G Γ.val.degree) (D Γ.val.degree).topology ε}
    (hXY : HEq X Y) (hX : Δ.IsSocleRepresentation X) : Γ.IsSocleRepresentation Y := by
  obtain ⟨ω, hω⟩ := hX
  have hr : Δ.val.rank = Γ.val.rank := KPSegment.rank_eq_of_support_subset hs.le
  have hl : Δ.val.length = Γ.val.length := by
    simpa only [KPCuspidalSegment.support_ncard] using congrArg Set.ncard hs
  have h := (Δ.constituents_of_support_eq Γ hr hl hs ω X).1 hω
  have key := ndrec_eq_of_heq
    (P := fun s => KPGenuineSmoothRep.{u, u} (G s) (D s).topology ε) (congrArg₂ Nat.mul hl hr) hXY
  subst key
  exact ⟨_, h⟩

/-- A representation `L(Δ)` of a cuspidal segment is a representation `L(Γ)` of every
cuspidal segment `Γ` with the same support. -/
theorem KPCuspidalSegment.IsHeadRepresentation.of_support_eq
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hs : Δ.val.support = Γ.val.support)
    {X : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε}
    {Y : KPGenuineSmoothRep.{u, u} (G Γ.val.degree) (D Γ.val.degree).topology ε}
    (hXY : HEq X Y) (hX : Δ.IsHeadRepresentation X) : Γ.IsHeadRepresentation Y := by
  obtain ⟨ω, hω⟩ := hX
  have hr : Δ.val.rank = Γ.val.rank := KPSegment.rank_eq_of_support_subset hs.le
  have hl : Δ.val.length = Γ.val.length := by
    simpa only [KPCuspidalSegment.support_ncard] using congrArg Set.ncard hs
  have h := (Δ.constituents_of_support_eq Γ hr hl hs ω X).2 hω
  have key := ndrec_eq_of_heq
    (P := fun s => KPGenuineSmoothRep.{u, u} (G s) (D s).topology ε) (congrArg₂ Nat.mul hl hr) hXY
  subst key
  exact ⟨_, h⟩

end Generic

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
/-- For the Hilbert-pairing family, `KPProductAssociativityStatement` gives associativity of
products for isomorphic outer factors. -/
theorem kpProductAssociativityProperty_hilbertFamily (h : KPProductAssociativityStatement.{u}) :
    KPProductAssociativityProperty hn hA Kₕ H c D ε := by
  intro r C hC S hS φ hφ X hX mS ωS τS hτS mC hB mB ω τC τB hτC hτB hXS
  exact (h F n hζ hn hA H hH c hc ψ hψ D ε r C hC S hS φ hφ X hX mS ωS τS hτS mC hB mB ω τC τB
    hτC hτB).2.2 hXS

include hH hψ in
/-- For the Hilbert-pairing family, `KPOneBlockProductStatement` gives induction along a single
block. -/
theorem kpOneBlockProductProperty_hilbertFamily (h : KPOneBlockProductStatement.{u}) :
    KPOneBlockProductFor hn hA Kₕ H c D ε :=
  kpOneBlockProductFor_of_statement h F n hζ hn hA H hH c hc ψ hψ D ε

include hH hψ in
/-- For the Hilbert-pairing family, `KPIrreducibleProductCommutationStatement` gives commutation
of irreducible products. -/
theorem kpProductCommutationProperty_hilbertFamily
    (h : KPIrreducibleProductCommutationStatement.{u}) :
    KPProductCommutationProperty hn hA Kₕ H c D ε := by
  intro r B hB π hπ m m' ω τ τ' hτ hτ'
  exact h F n hζ hn hA H hH c hc ψ hψ D ε r B hB π hπ m m' ω τ τ' hτ hτ'


include hH hψ in
/-- For the Hilbert-pairing family, `KPTwoSegmentProductStatement` gives irreducibility of the
product of the representations `Z(Δ₁)` and `Z(Δ₂)` of two segments that are not weakly linked. -/
theorem hasIrreducibleUnlinkedPairs_socle_hilbertFamily (h : KPTwoSegmentProductStatement.{u}) :
    KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs
      (KPCuspidalSegment.IsSocleRepresentation (hn := hn) (hA := hA) (K := Kₕ) (D := D)
        (ε := ε)) := by
  intro Δ₁ Δ₂ hlink X₁ X₂ hX₁ hX₂ N hN ω m τ hτ
  obtain ⟨ω₁, h₁⟩ := hX₁
  obtain ⟨ω₂, h₂⟩ := hX₂
  subst hN
  have hh := h F n hζ hn hA H hH c hc ψ hψ D ε Δ₁ Δ₂ ω
  have hh1 := hh.1 ω₁ ω₂ X₁ X₂ h₁ h₂ m τ hτ
  have hh2 := hh1.2.1 hlink
  clear hh1 hh h
  exact_conv hh2

include hH hψ in
/-- For the Hilbert-pairing family, `KPTwoSegmentProductStatement` gives irreducibility of the
product of the representations `L(Δ₁)` and `L(Δ₂)` of two segments that are not weakly linked. -/
theorem hasIrreducibleUnlinkedPairs_head_hilbertFamily (h : KPTwoSegmentProductStatement.{u}) :
    KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs
      (KPCuspidalSegment.IsHeadRepresentation (hn := hn) (hA := hA) (K := Kₕ) (D := D)
        (ε := ε)) := by
  intro Δ₁ Δ₂ hlink X₁ X₂ hX₁ hX₂ N hN ω m τ hτ
  obtain ⟨ω₁, h₁⟩ := hX₁
  obtain ⟨ω₂, h₂⟩ := hX₂
  subst hN
  have hh := h F n hζ hn hA H hH c hc ψ hψ D ε Δ₁ Δ₂ ω
  have hh1 := hh.2 ω₁ ω₂ X₁ X₂ h₁ h₂ m τ hτ
  have hh2 := hh1.2.1 hlink
  clear hh1 hh h
  exact_conv hh2

include hH hψ in
/-- Every cuspidal segment of the Hilbert-pairing family has a representation `Z(Δ)`. -/
theorem KPCuspidalSegment.exists_isSocleRepresentation_hilbertFamily
    (Δ : KPCuspidalSegment.{u, u} hn hA Kₕ H c D ε) :
    ∃ X, KPCuspidalSegment.IsSocleRepresentation (hn := hn) (hA := hA) (K := Kₕ) (D := D)
      (ε := ε) Δ X := by
  have h := KPCuspidalSegment.exists_socle_head_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
    kpSegmentSocleHead Δ
  obtain ⟨ω, Z, L, hZ, hL⟩ := h
  exact ⟨Z, ω, hZ⟩

include hH hψ in
/-- Every cuspidal segment of the Hilbert-pairing family has a representation `L(Δ)`. -/
theorem KPCuspidalSegment.exists_isHeadRepresentation_hilbertFamily
    (Δ : KPCuspidalSegment.{u, u} hn hA Kₕ H c D ε) :
    ∃ X, KPCuspidalSegment.IsHeadRepresentation (hn := hn) (hA := hA) (K := Kₕ) (D := D)
      (ε := ε) Δ X := by
  have h := KPCuspidalSegment.exists_socle_head_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
    kpSegmentSocleHead Δ
  obtain ⟨ω, Z, L, hZ, hL⟩ := h
  exact ⟨L, ω, hL⟩

include hH hψ in
/-- For the Hilbert-pairing family, the representations `Z(Δ)` form a coherent choice. -/
theorem isCoherent_isSocleRepresentation_hilbertFamily :
    KPSegmentRepresentationChoice.IsCoherent
      (KPCuspidalSegment.IsSocleRepresentation (hn := hn) (hA := hA) (K := Kₕ) (D := D)
        (ε := ε)) where
  exists_rep Δ :=
    KPCuspidalSegment.exists_isSocleRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε Δ
  isIrreducible Δ X hX := by
    obtain ⟨ω, hX⟩ := hX
    exact KPCuspidalSegment.socle_isIrreducible Δ ω X hX
  weaklyEquivalent Δ X Y hX hY :=
    KPCuspidalSegment.IsSocleRepresentation.weaklyEquivalent (hn := hn) (K := Kₕ) (D := D)
      (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
      (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hX hY
  of_support_eq Δ Γ hs X Y hXY hX :=
    KPCuspidalSegment.IsSocleRepresentation.of_support_eq (hn := hn) (K := Kₕ) (D := D) hs hXY hX

include hH hψ in
/-- For the Hilbert-pairing family, the representations `L(Δ)` form a coherent choice. -/
theorem isCoherent_isHeadRepresentation_hilbertFamily :
    KPSegmentRepresentationChoice.IsCoherent
      (KPCuspidalSegment.IsHeadRepresentation (hn := hn) (hA := hA) (K := Kₕ) (D := D)
        (ε := ε)) where
  exists_rep Δ :=
    KPCuspidalSegment.exists_isHeadRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε Δ
  isIrreducible Δ X hX := by
    obtain ⟨ω, hX⟩ := hX
    exact KPCuspidalSegment.head_isIrreducible Δ ω X hX
  weaklyEquivalent Δ X Y hX hY :=
    KPCuspidalSegment.IsHeadRepresentation.weaklyEquivalent (hn := hn) (K := Kₕ) (D := D)
      (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
      (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hX hY
  of_support_eq Δ Γ hs X Y hXY hX :=
    KPCuspidalSegment.IsHeadRepresentation.of_support_eq (hn := hn) (K := Kₕ) (D := D) hs hXY hX

include hH hψ in
/-- For the Hilbert-pairing family, assuming associativity, induction along one block,
commutation of irreducible products, Proposition 7.4 of Kaplan, Lapid and Zou, and that weakly
linked segments are in weak precedence order in one of the two directions, the ordered products
of the representations `Z(Δᵢ)`, and those of the representations `L(Δᵢ)`, along two allowed
enumerations of the same segments are isomorphic for every central character `ω`. -/
theorem KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    (hlink : ∀ a b : KPCuspidalSegment.{u, u} hn hA Kₕ H c D ε,
      a.IsWeaklyLinked b → a.WeaklyPrecedes b ∨ b.WeaklyPrecedes a)
    {r : ℕ} (d d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (hd : d.IsPrecedenceOrdered) (hd' : d'.IsPrecedenceOrdered)
    (hsame : d.multisegment.SameSegments d'.multisegment) :
    (∀ P P' : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε,
      d.IsSocleProduct ω P → d'.IsSocleProduct ω P' → Nonempty (P ≅ P')) ∧
    (∀ Q Q' : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε,
      d.IsCosocleProduct ω Q → d'.IsCosocleProduct ω Q' → Nonempty (Q ≅ Q')) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨-, -, -, h4, -⟩ := kpMultisegmentClassificationAtRank_zero Kₕ H c ε hn hA D
    exact h4 d d' ω hd hd' hsame
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  have hassoc' := kpProductAssociativityProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hassoc
  have hone' := kpOneBlockProductProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hone
  have hcomm' := kpProductCommutationProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hcomm
  have hcohZ := isCoherent_isSocleRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hcohL := isCoherent_isHeadRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hpairZ := hasIrreducibleUnlinkedPairs_socle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε htwo
  have hpairL := hasIrreducibleUnlinkedPairs_head_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε htwo
  refine ⟨fun P P' hP hP' => ?_, fun Q Q' hQ hQ' => ?_⟩
  · exact KPMultisegmentOrdering.IsProductOf.nonempty_iso_of_sameSegments hcohZ hassoc' hone'
      hcomm' hpairZ hcmp hskew hrad htorus hlink hr hd hd' hsame
      ((d.isSocleProduct_iff_isProductOf ω P).1 hP) ((d'.isSocleProduct_iff_isProductOf ω P').1 hP')
  · exact KPMultisegmentOrdering.IsProductOf.nonempty_iso_of_sameSegments hcohL hassoc' hone'
      hcomm' hpairL hcmp hskew hrad htorus hlink hr hd hd' hsame
      ((d.isCosocleProduct_iff_isProductOf ω Q).1 hQ)
      ((d'.isCosocleProduct_iff_isProductOf ω Q').1 hQ')

end Langlands.KazhdanPatterson
