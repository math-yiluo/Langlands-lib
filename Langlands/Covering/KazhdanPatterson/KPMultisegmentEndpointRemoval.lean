import Langlands.Covering.KazhdanPatterson.KPMultisegmentEndpointCollection
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductPeeling

/-! # Removing an extreme endpoint from a product -/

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

/-- In the given rank, every chosen product of pairwise weakly unlinked segments is
irreducible. -/
def KPSegmentRepresentationChoice.HasIrreducibleUnlinkedProductsAt
    (R : KPSegmentRepresentationChoice hn hA K H c D ε) (r : ℕ) : Prop :=
  ∀ (d : Ordering r) (ω : CenterChar r) (P : 𝓡 r),
    d.IsPairwiseWeaklyUnlinked → d.IsProductOf R ω P →
      letI := (D r).topology; P.obj.IsIrreducible

namespace KPMultisegmentOrdering

private theorem degree_pos_of_list_length_pos (l : List Seg) (hl : 0 < l.length) :
    0 < KPMultisegment.degree (l : Multiset Seg) := by
  cases l with
  | nil => simp at hl
  | cons Δ l =>
      rw [KPMultisegment.degree, Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.sum_cons]
      exact Nat.add_pos_left Δ.val.degree_pos _

private theorem reverseQuotient_of_both_products
    {a b r : ℕ} {ha : 0 < a} {hb : 0 < b} {h : a + b = r}
    {A : 𝓡 a} {B : 𝓡 b} {ω : CenterChar r} {P : 𝓡 r}
    (hP : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h A B) ω P)
    (hP' : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair b a hb ha ((Nat.add_comm b a).trans h)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hb ha ((Nat.add_comm b a).trans h) B A) ω P) :
    IsKPSubrepresentationAndReverseQuotient hn hA ha hb h A B P ω := by
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  exact ⟨P, P, hP, hP', SmoothRep.isSubrepresentation_self _, SmoothRep.isQuotient_self _⟩

variable [NeZero n] {R : KPSegmentRepresentationChoice hn hA K H c D ε}

private def HasRemovalMaps {r a t : ℕ} (d : Ordering r) (dA : Ordering a) (dt : Ordering t)
    (R : KPSegmentRepresentationChoice hn hA K H c D ε)
    (ha : 0 < a) (ht : 0 < t) (h : a + t = r) : Prop :=
  ∀ (ωT : CenterChar t) (T : 𝓡 t), dt.IsProductOf R ωT T →
    ∀ (ω : CenterChar r) (P : 𝓡 r), d.IsProductOf R ω P →
      ∃ (ωA : CenterChar a) (A : 𝓡 a),
        dA.IsProductOf R ωA A ∧
        (letI := (D a).topology; A.obj.IsIrreducible) ∧
        IsKPSubrepresentationAndReverseQuotient hn hA ha ht h A T P ω

/-- Removing an endpoint leaves a positive-rank, weakly unlinked residual enumeration.
Any product of the original enumeration embeds in the singleton followed by a product of the
residual enumeration and is a quotient of their reversed product. -/
def HasEndpointRemoval {r : ℕ} (d : Ordering r) (e : KPSegmentEndpoint)
    (R : KPSegmentRepresentationChoice hn hA K H c D ε) (χ : WeakClass) : Prop :=
  ∃ (ΔA : Seg) (t : ℕ) (ht : 0 < t) (h : ΔA.val.degree + t = r) (dt : Ordering t),
    ΔA.val.length = 1 ∧ ΔA.memberWeakClass 0 = χ ∧
    dt.IsPairwiseWeaklyUnlinked ∧ dt.OccursOnlyAtEndpoint e χ ∧ ¬ dt.HasOnlySingletonClass χ ∧
    HasRemovalMaps d (single ΔA) dt R ΔA.val.degree_pos ht h

private theorem exists_shortest_with_residual {r : ℕ} {d : Ordering r}
    (hUn : d.IsPairwiseWeaklyUnlinked)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {e : KPSegmentEndpoint} {χ : WeakClass}
    (hEnd : d.OccursOnlyAtEndpoint e χ) (hOcc : χ ∈ d.weakSupportMultiset) :
    ∃ (Δ : Seg) (l : List Seg), e.weakClass Δ = χ ∧
      (List.ofFn d.segments).Perm (Δ :: l) ∧
      (ofList l).IsPairwiseWeaklyUnlinked ∧
      ∀ hLong : 1 < Δ.val.length,
        (ofList (e.truncate Δ hLong :: l)).IsPairwiseWeaklyUnlinked := by
  have hOccursAtEndpoint : ∃ i : Fin d.length, e.weakClass (d.segments i) = χ :=
    OccursOnlyAtEndpoint.exists_endpoint_class (d := d) hEnd hOcc
  obtain ⟨i, hi, hmin⟩ := exists_shortest_segment_at_endpoint (d := d) e (χ := χ) hOccursAtEndpoint
  obtain ⟨l, hl, hUnC, hUnTrunc⟩ := IsPairwiseWeaklyUnlinked.exists_cons_perm_of_shortest_at_endpoint
    (d := d) hUn hUnique e i
    (fun j hj => hmin j (hj.symm.trans hi))
  exact ⟨d.segments i, l, hi, hl, hUnC, hUnTrunc⟩

private theorem removalMaps_of_singleton
    (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    {r a t : ℕ} {d : Ordering r} {dA : Ordering a} {dt : Ordering t}
    (ha : 0 < a) (ht : 0 < t)
    (h : a + t = r) (hUn : d.IsPairwiseWeaklyUnlinked)
    (hLen : dA.length = 1)
    (hPerm : (List.ofFn d.segments).Perm (List.ofFn dA.segments ++ List.ofFn dt.segments))
    (hTIrr : ∀ ωT T, dt.IsProductOf R ωT T →
      letI := (D t).topology; T.obj.IsIrreducible) :
    HasRemovalMaps d dA dt R ha ht h := by
  intro ωT T hPT ω P hP
  obtain ⟨ωA, A, hPA, hAi⟩ := exists_isProductOf_of_length_eq_one hR hcalc.oneBlockProduct
    (fun hs B => hcalc.mapData _ hs B) hcalc.skew hcalc.radical hcalc.torus
    ha dA hLen
  have hTi := hTIrr ωT T hPT
  have hPPair := hUn.isKPInducedProduct_pair_of_list_perm ha ht h hPerm
    hR hpair hcalc hcomm hlink hPA hPT hAi hTi hP
  have hMaps : IsKPSubrepresentationAndReverseQuotient hn hA ha ht h A T P ω :=
    reverseQuotient_of_both_products (ha := ha) (hb := ht) (h := h)
      (A := A) (B := T) (P := P) (ω := ω) hPPair.1 hPPair.2
  exact ⟨ωA, A, hPA, hAi, hMaps⟩

private theorem removalMaps_of_split
    (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    {r a b s cRank t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < cRank) (ht : 0 < t)
    (hCut : a + b = s) (hSum : s + cRank = r) (hSumBC : b + cRank = t) (hSumAT : a + t = r)
    {d : Ordering r} {dA : Ordering a} {dB : Ordering b} {dS : Ordering s}
    {dC : Ordering cRank} {dt : Ordering t}
    (hUn : d.IsPairwiseWeaklyUnlinked) (hUnT : dt.IsPairwiseWeaklyUnlinked)
    (hPerm : (List.ofFn d.segments).Perm (List.ofFn dS.segments ++ List.ofFn dC.segments))
    (hPermT : (List.ofFn dt.segments).Perm (List.ofFn dB.segments ++ List.ofFn dC.segments))
    {ωA : CenterChar a} {ωB : CenterChar b} {ωS : CenterChar s} {ωC : CenterChar cRank}
    {A : 𝓡 a} {B : 𝓡 b} {S : 𝓡 s} {C : 𝓡 cRank}
    (hPA : dA.IsProductOf R ωA A) (hPB : dB.IsProductOf R ωB B)
    (hPS : dS.IsProductOf R ωS S) (hPC : dC.IsProductOf R ωC C)
    (hAi : letI := (D a).topology; A.obj.IsIrreducible)
    (hBi : letI := (D b).topology; B.obj.IsIrreducible)
    (hSi : letI := (D s).topology; S.obj.IsIrreducible)
    (hCi : letI := (D cRank).topology; C.obj.IsIrreducible)
    (hSplit : IsKPSubrepresentationAndReverseQuotient hn hA ha hb hCut A B S ωS)
    (hTIrr : ∀ ωT T, dt.IsProductOf R ωT T →
      letI := (D t).topology; T.obj.IsIrreducible) :
    HasRemovalMaps d dA dt R ha ht hSumAT := by
  intro ωT T hPT ω P hP
  have hs : 0 < s := by omega
  have hPPair := hUn.isKPInducedProduct_pair_of_list_perm hs hc hSum hPerm
    hR hpair hcalc hcomm hlink hPS hPC hSi hCi hP
  have hTPair := hUnT.isKPInducedProduct_pair_of_list_perm hb hc hSumBC hPermT
    hR hpair hcalc hcomm hlink hPB hPC hBi hCi hPT
  have hSCPair : IsKPSubrepresentationAndReverseQuotient hn hA hs hc hSum S C P ω :=
    reverseQuotient_of_both_products (ha := hs) (hb := hc) (h := hSum)
      (A := S) (B := C) (P := P) (ω := ω) hPPair.1 hPPair.2
  have hTi := hTIrr ωT T hPT
  have hMaps : IsKPSubrepresentationAndReverseQuotient hn hA ha ht hSumAT A T P ω :=
    hcalc.reassociate_reverseQuotient_right ha hb hc hCut hSumBC hSum
      (A := A) (B := B) (C := C) (S := S) (T := T) (X := P)
      hAi hBi hCi hSi hTi hSplit hSCPair hTPair.1 hTPair.2
  exact ⟨ωA, A, hPA, hAi, hMaps⟩

private theorem removalMaps_of_truncation
    (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    {e : KPSegmentEndpoint} (hSplit : e.HasSplitMaps R)
    (Δ : Seg) (hLong : 1 < Δ.val.length)
    {r b t : ℕ} (hb : 0 < b) (ht : 0 < t) (hSum : Δ.val.degree + b = r)
    (hSumBC : (e.truncate Δ hLong).val.degree + b = t)
    (hSumAT : (e.singleton Δ).val.degree + t = r)
    {d : Ordering r} {dC : Ordering b} {dt : Ordering t}
    (hUn : d.IsPairwiseWeaklyUnlinked) (hUnT : dt.IsPairwiseWeaklyUnlinked)
    (hPermC : (List.ofFn d.segments).Perm (Δ :: List.ofFn dC.segments))
    (hPermT : (List.ofFn dt.segments).Perm (e.truncate Δ hLong :: List.ofFn dC.segments))
    {ωC : CenterChar b} {C : 𝓡 b} (hPC : dC.IsProductOf R ωC C)
    (hCi : letI := (D b).topology; C.obj.IsIrreducible)
    (hTIrr : ∀ ωT T, dt.IsProductOf R ωT T →
      letI := (D t).topology; T.obj.IsIrreducible) :
    HasRemovalMaps d (single (e.singleton Δ)) dt R (e.singleton Δ).val.degree_pos ht hSumAT := by
  let ΔA := e.singleton Δ
  let ΔB := e.truncate Δ hLong
  obtain ⟨A, hA'⟩ := hR.exists_rep ΔA
  obtain ⟨B, hB⟩ := hR.exists_rep ΔB
  obtain ⟨S, hS⟩ := hR.exists_rep Δ
  have hAi := hR.isIrreducible ΔA A hA'
  have hBi := hR.isIrreducible ΔB B hB
  have hSi := hR.isIrreducible Δ S hS
  obtain ⟨ωA, hωA⟩ := exists_centralCharacter_of_irreducible_genuine A hAi
  obtain ⟨ωB, hωB⟩ := exists_centralCharacter_of_irreducible_genuine B hBi
  obtain ⟨ωS, hωS, hSsplit⟩ := hSplit Δ hLong hS hA' hB
  have hPA := single_isProductOf hR hcalc ΔA hA' hωA
  have hPS := single_isProductOf hR hcalc Δ hS hωS
  have hPB := single_isProductOf hR hcalc ΔB hB hωB
  have hCut := e.singleton_degree_add_truncate_degree Δ hLong
  exact removalMaps_of_split hR hpair hcalc hcomm hlink ΔA.val.degree_pos ΔB.val.degree_pos hb
    ht hCut hSum hSumBC hSumAT (dS := single Δ) (dB := single ΔB) hUn hUnT
    (by simpa only [ofFn_single, List.singleton_append] using hPermC)
    (by simpa only [ofFn_single, List.singleton_append] using hPermT)
    hPA hPB hPS hPC hAi hBi hSi hCi hSsplit hTIrr

/-- Given irreducibility in smaller ranks, one can peel a singleton of an endpoint class
from an unlinked product with at least two factors and a segment outside the singleton class.
The residual enumeration remains unlinked and retains the endpoint condition. -/
theorem IsPairwiseWeaklyUnlinked.exists_endpoint_removal
    (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {e : KPSegmentEndpoint} (hSplit : e.HasSplitMaps R)
    {r : ℕ} {d : Ordering r} (hMany : 1 < d.length) (hUn : d.IsPairwiseWeaklyUnlinked)
    (hSmaller : ∀ b < r, R.HasIrreducibleUnlinkedProductsAt b)
    {χ : WeakClass} (hOcc : χ ∈ d.weakSupportMultiset) (hEnd : d.OccursOnlyAtEndpoint e χ)
    (hMixed : ¬ d.HasOnlySingletonClass χ) :
    d.HasEndpointRemoval e R χ := by
  obtain ⟨Δ, l, hClassΔ, hl, hUnC, hUnTrunc⟩ := exists_shortest_with_residual hUn hUnique hEnd hOcc
  let b := KPMultisegment.degree (l : Multiset Seg)
  let dC := ofList l
  have hb : 0 < b := degree_pos_of_list_length_pos l (by
    have hlen := hl.length_eq
    rw [List.length_ofFn, List.length_cons] at hlen
    omega)
  have hPermC : (List.ofFn d.segments).Perm (Δ :: List.ofFn dC.segments) := by
    simpa [dC] using hl
  have hSum := degree_add_of_list_perm_cons hPermC
  have hbc : b < r := by have := Δ.val.degree_pos; omega
  have hEndC : dC.OccursOnlyAtEndpoint e χ := by
    apply occursOnlyAtEndpoint_iff_forall_mem.mpr
    intro Γ hΓ
    exact (occursOnlyAtEndpoint_iff_forall_mem.mp hEnd) Γ
      (hPermC.mem_iff.mpr (List.mem_cons_of_mem _ hΓ))
  by_cases hLong : 1 < Δ.val.length
  · let ΔA := e.singleton Δ
    let ΔB := e.truncate Δ hLong
    let t := KPMultisegment.degree ((ΔB :: l : List Seg) : Multiset Seg)
    let dt := ofList (ΔB :: l)
    have hSumBC : ΔB.val.degree + b = t :=
      degree_add_of_list_perm_cons (d := dt) (l := dC) (by simp [dt, dC])
    have ht : 0 < t := by omega
    have hCut := e.singleton_degree_add_truncate_degree Δ hLong
    have hSumAT : ΔA.val.degree + t = r := by
      change ΔA.val.degree + ΔB.val.degree = Δ.val.degree at hCut
      omega
    have htr : t < r := by have := ΔA.val.degree_pos; omega
    have hBaway (j : ℕ) (hj : j < ΔB.val.length) : ΔB.memberWeakClass j ≠ χ := by
      rw [← hClassΔ]
      exact e.truncate_memberWeakClass_ne Δ hLong hj
    have hEndT : dt.OccursOnlyAtEndpoint e χ := by
      apply occursOnlyAtEndpoint_iff_forall_mem.mpr
      intro Γ hΓ j hj he
      rw [show List.ofFn dt.segments = ΔB :: l by simp [dt], List.mem_cons] at hΓ
      rcases hΓ with rfl | hΓ
      · exact (hBaway j hj he).elim
      · exact occursOnlyAtEndpoint_iff_forall_mem.mp hEndC Γ (by simpa [dC] using hΓ) j hj he
    have hMixedT : ¬ dt.HasOnlySingletonClass χ := by
      intro hpure
      have hB := hasOnlySingletonClass_iff_forall_mem.mp hpure ΔB (by simp [dt])
      exact hBaway 0 ΔB.val.length_pos hB.2
    have hUnT : dt.IsPairwiseWeaklyUnlinked := hUnTrunc hLong
    obtain ⟨m, -⟩ := hcalc.mapData b hb dC.shape
    obtain ⟨ωC, C, hPC⟩ := dC.exists_isProductOf hR hb m hcalc.skew hcalc.radical hcalc.torus
    have hCi := hSmaller b hbc dC ωC C hUnC hPC
    exact ⟨ΔA, t, ht, hSumAT, dt, e.singleton_length Δ,
      (e.singleton_memberWeakClass_zero Δ).trans hClassΔ, hUnT, hEndT, hMixedT,
      removalMaps_of_truncation hR hpair hcalc hcomm hlink hSplit Δ hLong hb ht
        hSum hSumBC hSumAT hUn hUnT hPermC (by simp [dt, dC, ΔB]) hPC hCi
        (fun ωT T hPT => hSmaller t htr dt ωT T hUnT hPT)⟩
  · have hLen : Δ.val.length = 1 := by have := Δ.val.length_pos; omega
    have hClass : Δ.memberWeakClass 0 = χ := by
      cases e <;> simpa [KPSegmentEndpoint.weakClass, KPSegmentEndpoint.offset, hLen] using hClassΔ
    have hMixedC : ¬ dC.HasOnlySingletonClass χ := by
      intro hPure
      apply hMixed
      apply hasOnlySingletonClass_iff_forall_mem.mpr
      intro Γ hΓ
      rcases List.mem_cons.mp (hPermC.mem_iff.mp hΓ) with rfl | hΓ
      · exact ⟨hLen, hClass⟩
      · exact hasOnlySingletonClass_iff_forall_mem.mp hPure Γ hΓ
    exact ⟨Δ, b, hb, hSum, dC, hLen, hClass, hUnC, hEndC, hMixedC,
      removalMaps_of_singleton hR hpair hcalc hcomm hlink Δ.val.degree_pos hb hSum hUn
        (dA := single Δ) rfl (by simpa only [ofFn_single, List.singleton_append] using hPermC)
        (fun ωT T hPT => hSmaller b hbc dC ωT T hUnC hPT)⟩

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
