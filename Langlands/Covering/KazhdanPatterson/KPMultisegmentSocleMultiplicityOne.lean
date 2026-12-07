import Langlands.Covering.KazhdanPatterson.KPMultisegmentLastClassGrouping
import Langlands.Covering.KazhdanPatterson.KPMultisegmentEnumerationClause
import Langlands.Covering.KazhdanPatterson.KPUnlinkedProductIrreducibilityStatement
import Langlands.Covering.KazhdanPatterson.KPProductMultiplicityOneStatement
import Langlands.Representation.Classification.ExactImageEndpoints

/-! # The irreducible socle of an ordered product of segment socles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u uG uV

section Socle

variable {G : Type uG} [Group G] [TopologicalSpace G] {A D : SmoothRep.{0, uG, uV} ℂ G}

end Socle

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

omit [NeZero n] in
/-- The segments of an ordering whose segments all end with a member of the weak class `x` have
cuspidal rank `x.1`. -/
theorem KPMultisegmentOrdering.rank_eq_of_hasCommonLastClass {s : ℕ}
    {d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε s} {x : KPWeakClass hn Kₕ H c D ε}
    (hx : d.HasCommonLastClass x) (i : Fin d.length) : (d.segments i).val.rank = x.1 := by
  rw [← hx i]
  rfl

include hH hψ in
/-- **The tail condition for a group of segments with a common last member**, for the
Hilbert-pairing family and an ordering of any positive rank. -/
theorem KPMultisegmentOrdering.kpJacquetTailAvoids_of_hasCommonLastClass_hilbertFamily
    {s : ℕ} (hs : 0 < s) (d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε s)
    (x : KPWeakClass hn Kₕ H c D ε) (hx : d.HasCommonLastClass x)
    (ω : Subgroup.center (Gₕ s).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (Gₕ s) (D s).topology ε)
    (hP : d.IsSocleProduct ω P) (hPirr : letI := (D s).topology; P.obj.IsIrreducible)
    {T : Multiset (KPWeakClass hn Kₕ H c D ε)} (hxT : x ∉ T) :
    KPJacquetTailAvoids hn hA Kₕ H c D ε P T := by
  have hlen := d.length_pos_of_degree_pos hs
  have hrank := KPMultisegmentOrdering.rank_eq_of_hasCommonLastClass H hn hA c hc ψ D ε hx
  have hd₀ : 0 < x.1 := hrank ⟨0, hlen⟩ ▸ (d.segments ⟨0, hlen⟩).val.rank_pos
  have hsN : s = (∑ k, (d.segments k).val.length) * x.1 := by
    rw [Finset.sum_mul]
    refine d.degree_sum.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [← hrank k]
  have hN : 0 < ∑ k, (d.segments k).val.length :=
    Finset.sum_pos (fun k _ => (d.segments k).val.length_pos) ⟨⟨0, hlen⟩, Finset.mem_univ _⟩
  generalize ∑ k, (d.segments k).val.length = N at hsN hN
  subst hsN
  exact d.kpJacquetTailAvoids_of_isSocleProduct
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε) (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)
    (fun s hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C)
    (fun _ _ _ _ => rfl) hd₀ hN hrank x hx ω P hP hPirr hxT

include hH hψ in
/-- For the Hilbert-pairing family, every weak cuspidal support of an irreducible product of
the socles of the segments of an ordering whose segments all end with a member of one weak class
is the multiset of the letters of the cuspidal word of the ordering. -/
theorem KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_cuspidalWord_hilbertFamily
    {s : ℕ} (hs : 0 < s) (d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε s)
    (x : KPWeakClass hn Kₕ H c D ε) (hx : d.HasCommonLastClass x)
    (ω : Subgroup.center (Gₕ s).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (Gₕ s) (D s).topology ε)
    (hP : d.IsSocleProduct ω P) (hPirr : letI := (D s).topology; P.obj.IsIrreducible)
    {T : Multiset (KPWeakClass hn Kₕ H c D ε)}
    (hT : IsKPWeakCuspidalSupport hn hA Kₕ H c D ε P T) :
    T = (d.cuspidalWord : Multiset (KPWeakClass hn Kₕ H c D ε)) := by
  have hlen := d.length_pos_of_degree_pos hs
  have hrank := KPMultisegmentOrdering.rank_eq_of_hasCommonLastClass H hn hA c hc ψ D ε hx
  have hd₀ : 0 < x.1 := hrank ⟨0, hlen⟩ ▸ (d.segments ⟨0, hlen⟩).val.rank_pos
  rw [d.isKPWeakCuspidalSupport_eq_of_isSocleProduct
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε) (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)
    (fun s hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C)
    (fun _ _ _ _ => rfl) hs hd₀ hrank ω P hP hPirr hT, Fin.univ_val_map]
  rfl

include hH hψ in
/-- **The socle half of clause 5 of `KPMultisegmentClassificationAtRank`** (Kaplan, Lapid and Zou,
Theorem 7.5: `soc(ζ(𝔪)_ω)` is irreducible and occurs with multiplicity one). For the
Hilbert-pairing family, under the segment socle and cosocle theorem, associativity, induction
along one block, commutation of irreducible products, the two-segment theorem (Proposition 7.4),
irreducibility of products of pairwise unlinked segments and Lemma 5.8, let `d` be an ordering of
positive rank `r` in which no segment weakly precedes a later one, and let `P` be the ordered
product `Z(Δ₁) × ⋯ × Z(Δ_k)` along `d` for a central character `ω`. Then `P` has an irreducible
socle `Z`, which occurs in `P` with Jordan–Hölder multiplicity one and on which the centre acts
by `ω`. -/
theorem KPMultisegmentOrdering.exists_irreducibleSocle_of_isSocleProduct_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    (hunl : KPUnlinkedProductIrreducibilityStatement.{u})
    (hmult : KPProductMultiplicityOneStatement.{u})
    {r : ℕ} (hr : 0 < r) (d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (hd : d.IsPrecedenceOrdered) (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε) (hP : d.IsSocleProduct ω P) :
    letI := (D r).topology
    ∃ Z : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε,
      IsIrreducibleSocle P.obj.representation Z.obj.representation ∧
        HasJordanHolderMultiplicity P.obj.obj Z.obj.obj 1 ∧
        HasScalarCharacter Z.obj.representation (Subgroup.center (Gₕ r).Extension).subtype ω := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hUnique : KPReducibilityExponentUnique hn hA Kₕ H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  have hcoh := isCoherent_isSocleRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hassoc' := kpProductAssociativityProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hassoc
  -- Regroup the segments by the weak class of their last members.
  obtain ⟨C, e, x, hms, hprec, hcl, hnot⟩ := d.exists_lastClassGrouping hExp
  have hcompat : d.IsCompatible ω :=
    KPMultisegmentOrdering.IsSocleProduct.isCompatible hcmp hskew hrad htorus hr hP
  have hweq : d.multisegment.IsWeaklyEquivalent (KPMultisegmentOrdering.flatten C e).multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr (by rw [hms])
  have hcompat' := (KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily hζ H
    hH hn hA c hc ψ hψ D ε hr d _ hweq ω).mp hcompat
  obtain ⟨Q, hQ⟩ := KPMultisegmentOrdering.exists_socleProduct_hilbertFamily hζ H hH hn hA c hc ψ
    hψ D ε hS hr (KPMultisegmentOrdering.flatten C e) ω hcompat'
  have hsame : d.multisegment.SameSegments (KPMultisegmentOrdering.flatten C e).multisegment := by
    unfold KPMultisegment.SameSegments
    rw [hms]
  obtain ⟨ePQ⟩ := (KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements
    hζ H hH hn hA c hc ψ hψ D ε hassoc hone hcomm htwo d _ ω hd hprec hsame).1 P Q hP hQ
  -- The group products are irreducible.
  have hgroup (i : Fin C.length) :
      ∃ (ωi : Subgroup.center (Gₕ (C.size i)).Extension →* ℂˣ)
        (X : KPGenuineSmoothRep.{u, u} (Gₕ (C.size i)) (D (C.size i)).topology ε),
        (e i).IsSocleProduct ωi X :=
    KPMultisegmentOrdering.exists_isProductOf hcoh (C.positive i) (e i)
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (C.positive i) (e i).shape)
      hskew hrad htorus
  choose ωS X hX using hgroup
  have hXirr (i : Fin C.length) : letI := (D (C.size i)).topology; (X i).obj.IsIrreducible :=
    hunl F n hζ hn hA H hH c hc ψ hψ D ε (C.size i) (e i)
      (fun k l _ => KPCuspidalSegment.not_isWeaklyLinked_of_lastWeakClass_eq hUnique
        ((hcl i k).trans (hcl i l).symm)) (ωS i) (X i) (Or.inl (hX i))
  -- The product along the grouped ordering is the induction of the group products.
  have hC : 0 < C.length := CuspidalSupport.length_pos_of_pos C hr
  let mC := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr C
  obtain ⟨τC, hτC, ⟨eQ⟩⟩ := (KPMultisegmentOrdering.exists_isProductOf_flatten_iff hcoh hassoc'
    hcmp hskew hrad htorus hr C e X hXirr ωS hX mC ω).1 Q hQ
  -- The tail condition of Lemma 5.8.
  have htail : ∀ (i : Fin C.length) (T : Fin C.length → Multiset (KPWeakClass hn Kₕ H c D ε)),
      (∀ j, i < j → IsKPWeakCuspidalSupport hn hA Kₕ H c D ε (X j) (T j)) →
      KPJacquetTailAvoids hn hA Kₕ H c D ε (X i) (∑ j ∈ Finset.univ.filter (i < ·), T j) := by
    intro i T hT
    refine (e i).kpJacquetTailAvoids_of_hasCommonLastClass_hilbertFamily hζ H hH hn hA c hc ψ hψ
      D ε (C.positive i) (x i) (hcl i) (ωS i) (X i) (hX i) (hXirr i) fun hmem => ?_
    obtain ⟨j, hj, hxj⟩ := Multiset.mem_sum.mp hmem
    have hij : i < j := (Finset.mem_filter.mp hj).2
    rw [(e j).isKPWeakCuspidalSupport_eq_cuspidalWord_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
      (C.positive j) (x j) (hcl j) (ωS j) (X j) (hX j) (hXirr j) (hT j hij)] at hxj
    exact hnot i j hij (Multiset.mem_coe.mp hxj)
  -- Lemma 5.8 gives the irreducible socle of the induction.
  obtain ⟨-, ⟨Y, hYirr, ⟨j, hj⟩, huniq, hmY⟩, -⟩ :=
    hmult F n hζ hn hA H hH c hc ψ hψ D ε r C hC X hXirr mC ω τC hτC htail
  let I := (kpNormalizedInduction (Gₕ r) (D r) hn ε C).obj τC
  have hsoc : IsIrreducibleSocle I.obj.representation Y.representation :=
    Langlands.Classification.isIrreducibleSocle_of_multiplicity hYirr j hj hmY
      fun E hE i hi => huniq E hE ⟨i, hi⟩
  let Z : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε :=
    ⟨Y, GenuineSmoothRep.property_of_injective (inl (Gₕ r)) ε j hj I.property⟩
  let φ := SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso (ePQ ≪≫ eQ).symm)
  have hPω := ((KPMultisegmentOrdering.isSocleProduct_iff_isProductOf d ω P).mp hP).hasCentralCharacter
  refine ⟨Z, Classification.IsIrreducibleSocle.of_equiv φ hsoc,
    (equivJordanHolderMultiplicityTransport ℂ _ _ _ _ _ φ (Representation.Equiv.refl _) 1).mp hmY,
    ?_⟩
  exact Classification.HasScalarCharacter.of_injective hPω
    (φ.toIntertwiningMap.comp (SmoothRep.hom j)) fun a b hab => hj (φ.injective hab)

/-- **The socle half of clause 5 of `KPMultisegmentClassificationAtRank` in rank `r`**, for the
Hilbert-pairing family: for every ordering `d` of rank `r` in which no segment weakly precedes a
later one, every character `ω` of the centre and every realization `P` of the product
`Z(Δ₁) × ⋯ × Z(Δ_k)` along `d` for `ω`, the representation `P` has an irreducible socle `Z`
which occurs in `P` with Jordan–Hölder multiplicity one and on which the centre acts by `ω`. -/
def KPMultisegmentSocleMultiplicityOneAtRank (r : ℕ) : Prop :=
  ∀ (d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ), d.IsPrecedenceOrdered →
    ∀ P : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε, d.IsSocleProduct ω P →
      letI := (D r).topology
      ∃ Z : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε,
        IsIrreducibleSocle P.obj.representation Z.obj.representation ∧
          HasJordanHolderMultiplicity P.obj.obj Z.obj.obj 1 ∧
          HasScalarCharacter Z.obj.representation (Subgroup.center (Gₕ r).Extension).subtype ω

include hH hψ in
/-- The socle half of clause 5 of `KPMultisegmentClassificationAtRank` holds in every positive
rank, under the statements assumed in
`KPMultisegmentOrdering.exists_irreducibleSocle_of_isSocleProduct_hilbertFamily`. -/
theorem kpMultisegmentSocleMultiplicityOneAtRank_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    (hunl : KPUnlinkedProductIrreducibilityStatement.{u})
    (hmult : KPProductMultiplicityOneStatement.{u}) {r : ℕ} (hr : 0 < r) :
    KPMultisegmentSocleMultiplicityOneAtRank H hn hA c hc ψ D ε r :=
  fun d ω hd P hP =>
    KPMultisegmentOrdering.exists_irreducibleSocle_of_isSocleProduct_hilbertFamily hζ H hH hn hA c
      hc ψ hψ D ε hS hassoc hone hcomm htwo hunl hmult hr d hd ω P hP

end Langlands.KazhdanPatterson
