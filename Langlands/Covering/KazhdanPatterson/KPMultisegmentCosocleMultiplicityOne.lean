import Langlands.Covering.KazhdanPatterson.KPMultisegmentFirstClassGrouping
import Langlands.Covering.KazhdanPatterson.KPMultisegmentSocleMultiplicityOne
import Langlands.Covering.KazhdanPatterson.KPReversedProductProof

/-! # The irreducible cosocle of an ordered product of segment heads -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u uG uV

section Head

variable {G : Type uG} [Group G] [TopologicalSpace G] {A E : SmoothRep.{0, uG, uV} ℂ G}

end Head

section Reverse

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection
    ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

local notation "𝒢" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

/-- **Metaplectic tensor products along a reversed shape.** If irreducible block
representations `π i.rev` have a metaplectic tensor product with central character `ω` along
the reversed shape `B.reverse`, then the `π i` have one with the same central character along
`B`: by `kpTensor_centralCharacter_values` and `exists_kpTensor_of_centralCharacter_values`,
both say that `ω` is genuine and takes at the lift of `a ^ n I` the product of the scalar power
values of the factors, a product that does not depend on their order. -/
theorem exists_kpTensor_of_reverse (B : BlockShape r) (hB : 0 < B.length) (hr : 0 < r)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      𝒢 s (GeneralLinear.Iwasawa.diagonalUnits t, GeneralLinear.Iwasawa.diagonalUnits v) =
        torusPairing H c t v)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε)
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (𝒢 r)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)) (hm : ∀ g, m.cochain g = 1)
    (m' : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B.reverse (fun i => K (B.reverse.size i)) H c) (𝒢 r)
      (MonoidHom.id (rootsOfUnity n F)) (B.reverse.leviEmbedding F)) (hm' : ∀ g, m'.cochain g = 1)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ' : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B.reverse)
    (hτ' : IsGenuineMetaplecticTensorProduct B.reverse n (𝒢 r) hn (D r) ε
      (fun i => K (B.reverse.size i)) H c m' hA (fun i => D (B.reverse.size i)) hB
      (fun i => π i.rev) ω τ') :
    ∃ τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B,
      IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m hA
        (fun i => D (B.size i)) hB π ω τ := by
  obtain ⟨h1, h2⟩ := kpTensor_centralCharacter_values B.reverse hB hr m' hm' hskew hrad htorus
    (fun i => π i.rev) (fun i => hirr i.rev) m' ω τ' hτ'
  exact exists_kpTensor_of_centralCharacter_values B hB hr m hm hskew hrad htorus π hirr m ω
    ⟨h1, fun a => (h2 a).trans (Equiv.prod_comp Fin.revPerm (fun i => kpScalarPowerValue (π i) a))⟩

end Reverse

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
/-- The segments of an ordering whose segments all begin with a member of the weak class `y`
have cuspidal rank `y.1`. -/
theorem KPMultisegmentOrdering.rank_eq_of_hasCommonFirstClass {s : ℕ}
    {d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε s} {y : KPWeakClass hn Kₕ H c D ε}
    (hy : d.HasCommonFirstClass y) (i : Fin d.length) : (d.segments i).val.rank = y.1 := by
  rw [← hy i]
  rfl

include hH hψ in
/-- **The tail condition for a group of segment heads with a common first member**, for the
Hilbert-pairing family and an ordering of any positive rank. -/
theorem KPMultisegmentOrdering.kpJacquetTailAvoids_of_hasCommonFirstClass_hilbertFamily
    {s : ℕ} (hs : 0 < s) (d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε s)
    (y : KPWeakClass hn Kₕ H c D ε) (hy : d.HasCommonFirstClass y)
    (ω : Subgroup.center (Gₕ s).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (Gₕ s) (D s).topology ε)
    (hP : d.IsCosocleProduct ω P) (hPirr : letI := (D s).topology; P.obj.IsIrreducible)
    {T : Multiset (KPWeakClass hn Kₕ H c D ε)} (hyT : y ∉ T) :
    KPJacquetTailAvoids hn hA Kₕ H c D ε P T := by
  have hlen := d.length_pos_of_degree_pos hs
  have hrank := KPMultisegmentOrdering.rank_eq_of_hasCommonFirstClass H hn hA c hc ψ D ε hy
  have hd₀ : 0 < y.1 := hrank ⟨0, hlen⟩ ▸ (d.segments ⟨0, hlen⟩).val.rank_pos
  have hsN : s = (∑ k, (d.segments k).val.length) * y.1 := by
    rw [Finset.sum_mul]
    refine d.degree_sum.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [← hrank k]
  have hN : 0 < ∑ k, (d.segments k).val.length :=
    Finset.sum_pos (fun k _ => (d.segments k).val.length_pos) ⟨⟨0, hlen⟩, Finset.mem_univ _⟩
  generalize ∑ k, (d.segments k).val.length = N at hsN hN
  subst hsN
  exact d.kpJacquetTailAvoids_of_isCosocleProduct
    (kpHeadIsReversedSocle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε)
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε) (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)
    (fun s hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C)
    (fun _ _ _ _ => rfl) hd₀ hN hrank y hy ω P hP hPirr hyT

include hH hψ in
/-- For the Hilbert-pairing family, every weak cuspidal support of an irreducible product of
the heads of the segments of an ordering whose segments all begin with a member of one weak
class is the multiset of the letters of the cuspidal word of the ordering. -/
theorem KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_cuspidalWord_head_hilbertFamily
    {s : ℕ} (hs : 0 < s) (d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε s)
    (y : KPWeakClass hn Kₕ H c D ε) (hy : d.HasCommonFirstClass y)
    (ω : Subgroup.center (Gₕ s).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (Gₕ s) (D s).topology ε)
    (hP : d.IsCosocleProduct ω P) (hPirr : letI := (D s).topology; P.obj.IsIrreducible)
    {T : Multiset (KPWeakClass hn Kₕ H c D ε)}
    (hT : IsKPWeakCuspidalSupport hn hA Kₕ H c D ε P T) :
    T = (d.cuspidalWord : Multiset (KPWeakClass hn Kₕ H c D ε)) := by
  have hlen := d.length_pos_of_degree_pos hs
  have hrank := KPMultisegmentOrdering.rank_eq_of_hasCommonFirstClass H hn hA c hc ψ D ε hy
  have hd₀ : 0 < y.1 := hrank ⟨0, hlen⟩ ▸ (d.segments ⟨0, hlen⟩).val.rank_pos
  exact d.isKPWeakCuspidalSupport_eq_cuspidalWord_of_isCosocleProduct
    (kpHeadIsReversedSocle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε)
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε) (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)
    (fun s hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C)
    (fun _ _ _ _ => rfl) hs hd₀ hrank ω P hP hPirr hT

set_option maxHeartbeats 1600000 in
include hH hψ in
/-- **The cosocle half of clause 5 of `KPMultisegmentClassificationAtRank`** (Kaplan, Lapid and
Zou, Theorem 7.5: `cosoc(λ(𝔪)_ω)` is irreducible and occurs with multiplicity one). For the
Hilbert-pairing family, under the segment socle and cosocle theorem, associativity, induction
along one block, commutation of irreducible products, the two-segment theorem (Proposition 7.4),
irreducibility of products of pairwise unlinked segments and Lemma 5.8, let `d` be an ordering
of positive rank `r` in which no segment weakly precedes a later one, and let `Q` be the ordered
product `L(Δ₁) × ⋯ × L(Δ_k)` along `d` for a central character `ω`. Then `Q` has an irreducible
cosocle `L`, which occurs in `Q` with Jordan–Hölder multiplicity one and on which the centre acts
by `ω`. -/
theorem KPMultisegmentOrdering.exists_irreducibleHead_of_isCosocleProduct_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    (hunl : KPUnlinkedProductIrreducibilityStatement.{u})
    (hmult : KPProductMultiplicityOneStatement.{u})
    {r : ℕ} (hr : 0 < r) (d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (hd : d.IsPrecedenceOrdered) (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (Q : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε) (hQ : d.IsCosocleProduct ω Q) :
    letI := (D r).topology
    ∃ L : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε,
      IsIrreducibleHead Q.obj.representation L.obj.representation ∧
        HasJordanHolderMultiplicity Q.obj.obj L.obj.obj 1 ∧
        HasScalarCharacter L.obj.representation (Subgroup.center (Gₕ r).Extension).subtype ω := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hUnique : KPReducibilityExponentUnique hn hA Kₕ H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  have hcoh := isCoherent_isHeadRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hassoc' := kpProductAssociativityProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hassoc
  -- Regroup the segments by the weak class of their first members.
  obtain ⟨B, e, y, hms, hprec, hcf, hnot⟩ := d.exists_firstClassGrouping hExp
  have hcompat : d.IsCompatible ω :=
    KPMultisegmentOrdering.IsCosocleProduct.isCompatible hcmp hskew hrad htorus hr hQ
  have hweq : d.multisegment.IsWeaklyEquivalent
      (KPMultisegmentOrdering.flatten B.reverse (fun i => e i.rev)).multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr (by rw [hms])
  have hcompat' := (KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily hζ H
    hH hn hA c hc ψ hψ D ε hr d _ hweq ω).mp hcompat
  obtain ⟨Q', hQ'⟩ := KPMultisegmentOrdering.exists_cosocleProduct_hilbertFamily hζ H hH hn hA c
    hc ψ hψ D ε hS hr (KPMultisegmentOrdering.flatten B.reverse (fun i => e i.rev)) ω hcompat'
  have hsame : d.multisegment.SameSegments
      (KPMultisegmentOrdering.flatten B.reverse (fun i => e i.rev)).multisegment := by
    unfold KPMultisegment.SameSegments
    rw [hms]
  obtain ⟨eQQ'⟩ := (KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements
    hζ H hH hn hA c hc ψ hψ D ε hassoc hone hcomm htwo d _ ω hd hprec hsame).2 Q Q' hQ hQ'
  -- The group products are irreducible.
  have hgroup (i : Fin B.length) :
      ∃ (ωi : Subgroup.center (Gₕ (B.size i)).Extension →* ℂˣ)
        (X : KPGenuineSmoothRep.{u, u} (Gₕ (B.size i)) (D (B.size i)).topology ε),
        (e i).IsCosocleProduct ωi X :=
    KPMultisegmentOrdering.exists_isProductOf hcoh (B.positive i) (e i)
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (B.positive i) (e i).shape)
      hskew hrad htorus
  choose ωS X hX using hgroup
  have hXirr (i : Fin B.length) : letI := (D (B.size i)).topology; (X i).obj.IsIrreducible :=
    hunl F n hζ hn hA H hH c hc ψ hψ D ε (B.size i) (e i)
      (fun k l _ => KPCuspidalSegment.not_isWeaklyLinked_of_firstWeakClass_eq hUnique
        ((hcf i k).trans (hcf i l).symm)) (ωS i) (X i) (Or.inr (hX i))
  -- The product along the regrouped ordering is the induction along `B.reverse` of the group
  -- products in reverse order, which is the opposite induction along `B`.
  have hB : 0 < B.length := CuspidalSupport.length_pos_of_pos B hr
  let mR := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr B.reverse
  let mB := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr B
  obtain ⟨τ', hτ', ⟨eQ'⟩⟩ := (KPMultisegmentOrdering.exists_isProductOf_flatten_iff hcoh hassoc'
    hcmp hskew hrad htorus hr B.reverse (fun i => e i.rev) (fun i => X i.rev)
    (fun i => hXirr i.rev) (fun i => ωS i.rev) (fun i => hX i.rev) mR ω).1 Q' hQ'
  obtain ⟨τ, hτ⟩ := exists_kpTensor_of_reverse B hB hr hskew hrad htorus X hXirr mB
    (fun _ => rfl) mR (fun _ => rfl) ω τ' hτ'
  obtain ⟨-, ⟨eRev⟩⟩ :=
    kpReversedProduct F n hζ hn hA H hH c hc ψ hψ D ε r B hB X hXirr mB mR ω τ τ' hτ hτ'
  -- The tail condition of Lemma 5.8.
  have htail : ∀ (i : Fin B.length) (T : Fin B.length → Multiset (KPWeakClass hn Kₕ H c D ε)),
      (∀ j, i < j → IsKPWeakCuspidalSupport hn hA Kₕ H c D ε (X j) (T j)) →
      KPJacquetTailAvoids hn hA Kₕ H c D ε (X i) (∑ j ∈ Finset.univ.filter (i < ·), T j) := by
    intro i T hT
    refine (e i).kpJacquetTailAvoids_of_hasCommonFirstClass_hilbertFamily hζ H hH hn hA c hc ψ
      hψ D ε (B.positive i) (y i) (hcf i) (ωS i) (X i) (hX i) (hXirr i) fun hmem => ?_
    obtain ⟨j, hj, hyj⟩ := Multiset.mem_sum.mp hmem
    have hij : i < j := (Finset.mem_filter.mp hj).2
    rw [(e j).isKPWeakCuspidalSupport_eq_cuspidalWord_head_hilbertFamily hζ H hH hn hA c hc ψ hψ
      D ε (B.positive j) (y j) (hcf j) (ωS j) (X j) (hX j) (hXirr j) (hT j hij)] at hyj
    exact hnot i j hij (Multiset.mem_coe.mp hyj)
  -- Lemma 5.8 gives the irreducible cosocle of the opposite induction.
  obtain ⟨-, -, ⟨Y, hYirr, ⟨q, hq⟩, huniq, hmY⟩⟩ :=
    hmult F n hζ hn hA H hH c hc ψ hψ D ε r B hB X hXirr mB ω τ hτ htail
  let Ī := (kpOppositeNormalizedInduction (Gₕ r) (D r) hn ε B).obj τ
  have hhead : IsIrreducibleHead Ī.obj.representation Y.representation :=
    Langlands.Classification.isIrreducibleHead_of_multiplicity hYirr q hq hmY
      fun W hW p hp => huniq W hW ⟨p, hp⟩
  let L : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε :=
    ⟨Y, GenuineSmoothRep.property_of_surjective (inl (Gₕ r)) ε q hq Ī.property⟩
  let φ := SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso (eQQ' ≪≫ eQ' ≪≫ eRev).symm)
  have hQω := KPMultisegmentOrdering.IsCosocleProduct.hasCentralCharacter hQ
  refine ⟨L, Classification.IsIrreducibleHead.of_equiv φ hhead,
    (equivJordanHolderMultiplicityTransport ℂ _ _ _ _ _ φ (Representation.Equiv.refl _) 1).mp hmY,
    ?_⟩
  refine Classification.HasScalarCharacter.of_surjective hQω
    ((SmoothRep.hom q).comp φ.symm.toIntertwiningMap) fun w => ?_
  obtain ⟨v, rfl⟩ := hq w
  exact ⟨φ v, by simp [Representation.IntertwiningMap.comp_apply]⟩

/-- **The cosocle half of clause 5 of `KPMultisegmentClassificationAtRank` in rank `r`**, for the
Hilbert-pairing family: for every ordering `d` of rank `r` in which no segment weakly precedes a
later one, every character `ω` of the centre and every realization `Q` of the product
`L(Δ₁) × ⋯ × L(Δ_k)` along `d` for `ω`, the representation `Q` has an irreducible cosocle `L`
which occurs in `Q` with Jordan–Hölder multiplicity one and on which the centre acts by `ω`. -/
def KPMultisegmentCosocleMultiplicityOneAtRank (r : ℕ) : Prop :=
  ∀ (d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ), d.IsPrecedenceOrdered →
    ∀ Q : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε, d.IsCosocleProduct ω Q →
      letI := (D r).topology
      ∃ L : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε,
        IsIrreducibleHead Q.obj.representation L.obj.representation ∧
          HasJordanHolderMultiplicity Q.obj.obj L.obj.obj 1 ∧
          HasScalarCharacter L.obj.representation (Subgroup.center (Gₕ r).Extension).subtype ω

include hH hψ in
/-- The cosocle half of clause 5 of `KPMultisegmentClassificationAtRank` holds in every positive
rank, under the statements assumed in
`KPMultisegmentOrdering.exists_irreducibleHead_of_isCosocleProduct_hilbertFamily`. -/
theorem kpMultisegmentCosocleMultiplicityOneAtRank_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    (hunl : KPUnlinkedProductIrreducibilityStatement.{u})
    (hmult : KPProductMultiplicityOneStatement.{u}) {r : ℕ} (hr : 0 < r) :
    KPMultisegmentCosocleMultiplicityOneAtRank H hn hA c hc ψ D ε r :=
  fun d ω hd Q hQ =>
    KPMultisegmentOrdering.exists_irreducibleHead_of_isCosocleProduct_hilbertFamily hζ H hH hn hA
      c hc ψ hψ D ε hS hassoc hone hcomm htwo hunl hmult hr d hd ω Q hQ

end Langlands.KazhdanPatterson
