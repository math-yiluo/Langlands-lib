import Langlands.Covering.KazhdanPatterson.KPMultisegmentEndpointRemoval
import Langlands.Covering.KazhdanPatterson.KPMultisegmentSmallProducts

/-! # Reduction of unlinked products to two segments and cuspidal powers -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

private abbrev Segment := KPCuspidalSegment.{u, u} hn hA K H c D ε
private abbrev SegmentOrdering := KPMultisegmentOrdering.{u, u} hn hA K H c D ε

local notation "Seg" => (Segment (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε))
local notation "Ordering" => (SegmentOrdering (hn := hn) (hA := hA) (K := K) (H := H) (c := c)
  (D := D) (ε := ε))
local notation "WeakClass" => KPWeakClass hn K H c D ε
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPGenuineSmoothRep (𝒢 s) (LocalSplitData.topology (D s)) ε
set_option quotPrecheck false in
local notation "CenterChar" s:max => (Subgroup.center (𝒢 s).Extension →* ℂˣ)

/-- Every chosen product of singleton segments in a single weak class is irreducible. -/
def KPSegmentRepresentationChoice.HasIrreducibleSingletonClassProducts
    (R : KPSegmentRepresentationChoice hn hA K H c D ε) : Prop :=
  ∀ (r : ℕ) (d : Ordering r) (χ : WeakClass) (ω : CenterChar r) (P : 𝓡 r),
    d.HasOnlySingletonClass χ → d.IsProductOf R ω P →
      letI := (D r).topology; P.obj.IsIrreducible

namespace KPMultisegmentOrdering

variable {R : KPSegmentRepresentationChoice hn hA K H c D ε}

private def IsEndpointGrouped {r : ℕ} (R : KPSegmentRepresentationChoice hn hA K H c D ε)
    (χ : WeakClass) (ω : CenterChar r) (P : 𝓡 r) : Prop :=
  ∃ (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a + b = r)
    (dA : Ordering a) (dB : Ordering b) (ωA : CenterChar a) (ωB : CenterChar b)
    (A : 𝓡 a) (B : 𝓡 b),
    dA.HasOnlySingletonClass χ ∧ χ ∉ dB.weakSupportMultiset ∧
    dA.IsProductOf R ωA A ∧ dB.IsProductOf R ωB B ∧
    (letI := (D a).topology; A.obj.IsIrreducible) ∧
    (letI := (D b).topology; B.obj.IsIrreducible) ∧
    IsKPSubrepresentationAndReverseQuotient hn hA ha hb h A B P ω

private def HasGroupedProduct {r : ℕ} (d : Ordering r)
    (R : KPSegmentRepresentationChoice hn hA K H c D ε) (χ : WeakClass) : Prop :=
  ∃ (ω : CenterChar r) (P : 𝓡 r), d.IsProductOf R ω P ∧ IsEndpointGrouped R χ ω P

private def ExistsEndpointGroupingAt (R : KPSegmentRepresentationChoice hn hA K H c D ε)
    (e : KPSegmentEndpoint) (r : ℕ) : Prop :=
  ∀ (d : Ordering r) (χ : WeakClass), d.IsPairwiseWeaklyUnlinked →
    χ ∈ d.weakSupportMultiset → d.OccursOnlyAtEndpoint e χ → (¬ d.HasOnlySingletonClass χ) →
    HasGroupedProduct d R χ

private theorem HasGroupedProduct.of_product {r : ℕ} {d : Ordering r} {χ : WeakClass}
    {ω : CenterChar r} {P : 𝓡 r} (hP : d.IsProductOf R ω P) (hGrouped : IsEndpointGrouped R χ ω P) :
    HasGroupedProduct d R χ :=
  ⟨ω, P, hP, hGrouped⟩

private theorem HasGroupedProduct.of_list_eq {r r' : ℕ} {d : Ordering r} {d' : Ordering r'}
    {χ : WeakClass} (h : List.ofFn d.segments = List.ofFn d'.segments)
    (hGrouped : HasGroupedProduct d' R χ) :
    HasGroupedProduct d R χ := by
  have hr : r = r' := by
    rw [← d.multisegment_degree, ← d'.multisegment_degree, multisegment, multisegment, h]
  subst r'
  exact (ext_of_ofFn_eq h).symm ▸ hGrouped

variable [NeZero n]

private theorem isIrreducible_of_isEndpointGrouped
    (hR : R.IsCoherent) (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPProductIrreducibilityCriterionFor hn hA K H c D ε)
    (hsupport : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hSupport : ∀ Δ π, R Δ π →
      IsKPWeakCuspidalSupport hn hA K H c D ε π Δ.weakSupportMultiset)
    {r : ℕ} {d : Ordering r} {χ : WeakClass} {ω : CenterChar r} {P : 𝓡 r}
    (hP : d.IsProductOf R ω P) (hGroup : IsEndpointGrouped R χ ω P) :
    letI := (D r).topology; P.obj.IsIrreducible := by
  obtain ⟨a, b, ha, hb, h, dA, dB, ωA, ωB, A, B, hAonly, hBaway, hPA, hPB, hAi, hBi, hMaps⟩ :=
    hGroup
  have hr : 0 < r := by omega
  have hAway S (hS : IsKPWeakCuspidalSupport hn hA K H c D ε B S) : χ ∉ S := by
    rw [hPB.weakCuspidalSupport_eq_sum_of_subrepresentation hcalc hb hR hSupport hBi
      (SmoothRep.isSubrepresentation_self _) hS]
    exact hBaway
  obtain ⟨hd, π, _, m, τ, hτ, ⟨i⟩⟩ := hP.exists_of_pos hr
  have hInd : IsKPInducedProduct hn hA K H c D ε d.shape hd π ω P := ⟨m, τ, hτ, ⟨i.symm⟩⟩
  exact hMaps.isIrreducible_of_singleton_class hcalc hcrit hsupport hR hSupport χ hAonly
    hPA hAi hBi hAway (hInd.nontrivial hr) hInd.hasFiniteLength

omit [NeZero n] in
private theorem hasOnlySingletonClass_single {Δ : Seg} {χ : WeakClass}
    (hl : Δ.val.length = 1) (hχ : Δ.memberWeakClass 0 = χ) :
    (single Δ).HasOnlySingletonClass χ :=
  fun _ => ⟨hl, hχ⟩

omit [NeZero n] in
private theorem isEndpointGrouped_of_maps {r a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = r) {dA : Ordering a} {dB : Ordering b} {χ : WeakClass}
    {ωA : CenterChar a} {ωB : CenterChar b} {ω : CenterChar r}
    {A : 𝓡 a} {B : 𝓡 b} {P : 𝓡 r}
    (hAonly : dA.HasOnlySingletonClass χ) (hBaway : χ ∉ dB.weakSupportMultiset)
    (hPA : dA.IsProductOf R ωA A) (hPB : dB.IsProductOf R ωB B)
    (hAi : letI := (D a).topology; A.obj.IsIrreducible)
    (hBi : letI := (D b).topology; B.obj.IsIrreducible)
    (hMaps : IsKPSubrepresentationAndReverseQuotient hn hA ha hb h A B P ω) :
    IsEndpointGrouped R χ ω P :=
  ⟨a, b, ha, hb, h, dA, dB, ωA, ωB, A, B, hAonly, hBaway, hPA, hPB, hAi, hBi, hMaps⟩

private theorem not_mem_weakSupport_of_single_truncate (e : KPSegmentEndpoint)
    (Δ : Seg) (hLong : 1 < Δ.val.length) :
    e.weakClass Δ ∉ (single (e.truncate Δ hLong)).weakSupportMultiset := by
  intro hOcc
  obtain ⟨_, j, hj⟩ := mem_weakSupportMultiset_iff.mp hOcc
  exact e.truncate_memberWeakClass_ne Δ hLong j.isLt hj

private theorem exists_grouping_of_single
    (hR : R.IsCoherent) (hcalc : KPProductCalculus hn hA K H c D ε)
    {e : KPSegmentEndpoint} (hSplit : e.HasSplitMaps R)
    (Δ : Seg) (hLong : 1 < Δ.val.length) {χ : WeakClass} (hχ : e.weakClass Δ = χ) :
    HasGroupedProduct (single Δ) R χ := by
  let ΔA := e.singleton Δ
  let ΔB := e.truncate Δ hLong
  obtain ⟨S, hS⟩ := hR.exists_rep Δ
  obtain ⟨A, hA'⟩ := hR.exists_rep ΔA
  obtain ⟨B, hB⟩ := hR.exists_rep ΔB
  have hAi := hR.isIrreducible ΔA A hA'
  have hBi := hR.isIrreducible ΔB B hB
  obtain ⟨ωA, hωA⟩ := exists_centralCharacter_of_irreducible_genuine A hAi
  obtain ⟨ωB, hωB⟩ := exists_centralCharacter_of_irreducible_genuine B hBi
  obtain ⟨ω, hω, hMaps⟩ := hSplit Δ hLong hS hA' hB
  have hBaway : χ ∉ (single ΔB).weakSupportMultiset :=
    hχ ▸ not_mem_weakSupport_of_single_truncate e Δ hLong
  have hPureA := hasOnlySingletonClass_single (e.singleton_length Δ)
    ((e.singleton_memberWeakClass_zero Δ).trans hχ)
  have hPA := single_isProductOf hR hcalc ΔA hA' hωA
  have hPB := single_isProductOf hR hcalc ΔB hB hωB
  have hPS := single_isProductOf hR hcalc Δ hS hω
  have hGrouped := isEndpointGrouped_of_maps ΔA.val.degree_pos ΔB.val.degree_pos
    (e.singleton_degree_add_truncate_degree Δ hLong) (dA := single ΔA) (dB := single ΔB)
    hPureA hBaway hPA hPB hAi hBi hMaps
  exact HasGroupedProduct.of_product hPS hGrouped

private theorem exists_grouping_of_length_eq_one
    (hR : R.IsCoherent) (hcalc : KPProductCalculus hn hA K H c D ε)
    {e : KPSegmentEndpoint} (hSplit : e.HasSplitMaps R)
    {r : ℕ} {d : Ordering r} (hLength : d.length = 1)
    {χ : WeakClass} (hOcc : χ ∈ d.weakSupportMultiset)
    (hEnd : d.OccursOnlyAtEndpoint e χ) (hMixed : ¬ d.HasOnlySingletonClass χ) :
    HasGroupedProduct d R χ := by
  have hLength' : (List.ofFn d.segments).length = 1 := List.length_ofFn.trans hLength
  obtain ⟨Δ, hList⟩ := List.length_eq_one_iff.mp hLength'
  obtain ⟨i, hi⟩ := hEnd.exists_endpoint_class hOcc
  have hiΔ : d.segments i = Δ := by
    have hm : d.segments i ∈ List.ofFn d.segments := List.mem_ofFn.mpr ⟨i, rfl⟩
    simpa [hList] using hm
  have hχ : e.weakClass Δ = χ := hiΔ ▸ hi
  have hLong : 1 < Δ.val.length := by
    by_contra h
    have hl : Δ.val.length = 1 := by have := Δ.val.length_pos; omega
    have hOff : e.offset Δ = 0 := by cases e <;> simp [KPSegmentEndpoint.offset, hl]
    apply hMixed
    rw [hasOnlySingletonClass_iff_forall_mem, hList]
    intro Γ hΓ
    obtain rfl : Γ = Δ := List.mem_singleton.mp hΓ
    exact ⟨hl, by simpa only [KPSegmentEndpoint.weakClass, hOff] using hχ⟩
  exact HasGroupedProduct.of_list_eq (d' := single Δ) (by simpa using hList)
    (exists_grouping_of_single hR hcalc hSplit Δ hLong hχ)

omit [NeZero n] in
private theorem hasOnlySingletonClass_append {a b : ℕ} {ha : 0 < a} {hb : 0 < b}
    {dA : Ordering a} {dB : Ordering b} {χ : WeakClass}
    (hA' : dA.HasOnlySingletonClass χ) (hB : dB.HasOnlySingletonClass χ) :
    (append ha hb rfl dA dB).HasOnlySingletonClass χ := by
  rw [hasOnlySingletonClass_iff_forall_mem, ofFn_append]
  intro Δ hΔ
  rcases List.mem_append.mp hΔ with hΔ | hΔ
  · exact hasOnlySingletonClass_iff_forall_mem.mp hA' Δ hΔ
  · exact hasOnlySingletonClass_iff_forall_mem.mp hB Δ hΔ

private theorem isEndpointGrouped_of_removal
    (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {e : KPSegmentEndpoint} {r : ℕ} {d : Ordering r} {χ : WeakClass}
    (hRemoval : d.HasEndpointRemoval e R χ)
    (hSmaller : ∀ b < r, R.HasIrreducibleUnlinkedProductsAt b)
    (hSmallerGroup : ∀ b < r, ExistsEndpointGroupingAt R e b)
    {ω : CenterChar r} {P : 𝓡 r} (hP : d.IsProductOf R ω P) :
    IsEndpointGrouped R χ ω P := by
  obtain ⟨ΔA, t, ht, h, dt, hLen, hClass, hUn, hEnd, hMixed, hRemove⟩ := hRemoval
  have ha := ΔA.val.degree_pos
  have htr : t < r := by omega
  have hPureA := hasOnlySingletonClass_single hLen hClass
  by_cases hOcc : χ ∈ dt.weakSupportMultiset
  · obtain ⟨ωT, T, hPT, hGrouped⟩ := hSmallerGroup t htr dt χ hUn hOcc hEnd hMixed
    obtain ⟨ωA, A, hPA, hAi, hMaps⟩ := hRemove ωT T hPT ω P hP
    obtain ⟨b, q, hb, hq, htSum, dB, dC, ωB, ωC, B, C, hPureB, hAway,
      hPB, hPC, hBi, hCi, hTMaps⟩ := hGrouped
    let dS := append ha hb rfl (single ΔA) dB
    have hPureS : dS.HasOnlySingletonClass χ := hasOnlySingletonClass_append hPureA hPureB
    have hSUn := hPureS.isPairwiseWeaklyUnlinked hUnique
    have hSpos : 0 < ΔA.val.degree + b := by omega
    have hSr : ΔA.val.degree + b < r := by omega
    obtain ⟨m, -⟩ := hcalc.mapData _ hSpos dS.shape
    obtain ⟨ωS, S, hPS⟩ := dS.exists_isProductOf hR hSpos m hcalc.skew hcalc.radical hcalc.torus
    have hSi := hSmaller _ hSr dS ωS S hSUn hPS
    have hTi := hSmaller t htr dt ωT T hUn hPT
    have hSPair := hSUn.isKPInducedProduct_pair_of_list_perm ha hb rfl
      (d₁ := single ΔA) (d₂ := dB)
      (by rw [show List.ofFn dS.segments = _ from ofFn_append _ _ _ _ _])
      hR hpair hcalc hcomm hlink hPA hPB hAi hBi hPS
    have hNew := hcalc.reassociate_reverseQuotient_left ha hb hq rfl htSum h
      hAi hBi hCi hSi hTi hTMaps hMaps hSPair.1 hSPair.2
    exact ⟨ΔA.val.degree + b, q, hSpos, hq, by omega, dS, dC, ωS, ωC, S, C,
      hPureS, hAway, hPS, hPC, hSi, hCi, hNew⟩
  · obtain ⟨m, -⟩ := hcalc.mapData t ht dt.shape
    obtain ⟨ωT, T, hPT⟩ := dt.exists_isProductOf hR ht m hcalc.skew hcalc.radical hcalc.torus
    have hTi := hSmaller t htr dt ωT T hUn hPT
    obtain ⟨ωA, A, hPA, hAi, hMaps⟩ := hRemove ωT T hPT ω P hP
    exact ⟨ΔA.val.degree, t, ha, ht, h, single ΔA, dt, ωA, ωT, A, T,
      hPureA, hOcc, hPA, hPT, hAi, hTi, hMaps⟩

end KPMultisegmentOrdering

namespace KPSegmentRepresentationChoice

open KPMultisegmentOrdering

variable [NeZero n]

/-- The unlinked-product argument reduces irreducibility in all ranks to weakly unlinked
pairs and products of singleton segments in the same weak class. -/
theorem hasIrreducibleUnlinkedProductsAt_of_singleton_class
    {R : KPSegmentRepresentationChoice hn hA K H c D ε}
    (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hcrit : KPProductIrreducibilityCriterionFor hn hA K H c D ε)
    (hsupport : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hSupport : ∀ Δ π, R Δ π →
      IsKPWeakCuspidalSupport hn hA K H c D ε π Δ.weakSupportMultiset)
    {e : KPSegmentEndpoint} (hSplit : e.HasSplitMaps R)
    (hpure : R.HasIrreducibleSingletonClassProducts) (r : ℕ) :
    R.HasIrreducibleUnlinkedProductsAt r := by
  suffices ∀ r, R.HasIrreducibleUnlinkedProductsAt r ∧ ExistsEndpointGroupingAt R e r by
    exact (this r).1
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      have hSmaller (b : ℕ) (h : b < r) := (ih b h).1
      have hSmallerGroup (b : ℕ) (h : b < r) := (ih b h).2
      have hGroup {d : Ordering r} (hMany : 1 < d.length) (hUn : d.IsPairwiseWeaklyUnlinked)
          {χ : WeakClass} (hOcc : χ ∈ d.weakSupportMultiset) (hEnd : d.OccursOnlyAtEndpoint e χ)
          (hMixed : ¬ d.HasOnlySingletonClass χ)
          {ω : CenterChar r} {P : 𝓡 r} (hP : d.IsProductOf R ω P) :
          IsEndpointGrouped R χ ω P :=
        isEndpointGrouped_of_removal hR hpair hcalc hcomm hlink hUnique
          (hUn.exists_endpoint_removal hR hpair hcalc hcomm hlink hUnique hSplit
            hMany hSmaller hOcc hEnd hMixed) hSmaller hSmallerGroup hP
      constructor
      · intro d ω P hUn hP
        by_cases hLength : d.length ≤ 1
        · exact hP.isIrreducible_of_length_le_one hLength
        obtain ⟨i, hEnd⟩ := d.exists_occursOnlyAtEndpoint (by omega) e
        let χ := e.weakClass (d.segments i)
        by_cases hPure : d.HasOnlySingletonClass χ
        · exact hpure r d χ ω P hPure hP
        have hOcc : χ ∈ d.weakSupportMultiset :=
          mem_weakSupportMultiset_iff.mpr ⟨i, ⟨e.offset _, e.offset_lt_length _⟩, rfl⟩
        exact isIrreducible_of_isEndpointGrouped hR hcalc hcrit hsupport hSupport hP
          (hGroup (by omega) hUn hOcc hEnd hPure hP)
      · intro d χ hUn hOcc hEnd hMixed
        obtain ⟨i, j, hj⟩ := mem_weakSupportMultiset_iff.mp hOcc
        have hLength := i.isLt
        by_cases hOne : d.length = 1
        · exact exists_grouping_of_length_eq_one hR hcalc hSplit hOne hOcc hEnd hMixed
        have hr : 0 < r := by
          rw [← d.degree_sum]
          exact lt_of_lt_of_le (d.segments i).val.degree_pos
            (Finset.single_le_sum (f := fun j => (d.segments j).val.degree)
              (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
        obtain ⟨m, -⟩ := hcalc.mapData r hr d.shape
        obtain ⟨ω, P, hP⟩ := d.exists_isProductOf hR hr m hcalc.skew hcalc.radical hcalc.torus
        exact ⟨ω, P, hP, hGroup (by omega) hUn hOcc hEnd hMixed hP⟩

end KPSegmentRepresentationChoice

end Langlands.KazhdanPatterson
