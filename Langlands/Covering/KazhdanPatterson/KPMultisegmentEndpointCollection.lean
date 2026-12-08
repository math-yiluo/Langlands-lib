import Langlands.Covering.KazhdanPatterson.KPMultisegmentEndpointPeeling
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductWeakSupport
import Langlands.Covering.KazhdanPatterson.KPReverseQuotientProducts
import Langlands.Covering.KazhdanPatterson.KPSegmentNestedCommutation

/-! # Collecting one extreme weak cuspidal class -/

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

namespace KPMultisegmentOrdering

/-- Every factor is a singleton of the given weak class. -/
def HasOnlySingletonClass {r : ℕ} (d : Ordering r) (χ : WeakClass) : Prop :=
  ∀ i, (d.segments i).val.length = 1 ∧ (d.segments i).memberWeakClass 0 = χ

/-- Sum of the multisets of weak classes of the members of the segments. -/
noncomputable def weakSupportMultiset {r : ℕ} (d : Ordering r) : Multiset WeakClass :=
  ∑ i, (d.segments i).weakSupportMultiset

theorem mem_weakSupportMultiset_iff {r : ℕ} {d : Ordering r} {χ : WeakClass} :
    χ ∈ d.weakSupportMultiset ↔
      ∃ (i : Fin d.length) (j : Fin (d.segments i).val.length),
        (d.segments i).memberWeakClass j = χ := by
  classical
  simp [weakSupportMultiset, Multiset.mem_sum, KPCuspidalSegment.weakSupportMultiset]

theorem occursOnlyAtEndpoint_iff_forall_mem {r : ℕ} {d : Ordering r}
    {e : KPSegmentEndpoint} {χ : WeakClass} :
    d.OccursOnlyAtEndpoint e χ ↔
      ∀ Δ ∈ List.ofFn d.segments, ∀ j < Δ.val.length,
        Δ.memberWeakClass j = χ → j = e.offset Δ := by
  constructor
  · intro h Δ hΔ j hj hjχ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hΔ
    exact h i j hj hjχ
  · intro h i j hj hjχ
    exact h (d.segments i) (List.mem_ofFn.mpr ⟨i, rfl⟩) j hj hjχ

theorem hasOnlySingletonClass_iff_forall_mem {r : ℕ} {d : Ordering r} {χ : WeakClass} :
    d.HasOnlySingletonClass χ ↔
      ∀ Δ ∈ List.ofFn d.segments, Δ.val.length = 1 ∧ Δ.memberWeakClass 0 = χ := by
  constructor
  · intro h Δ hΔ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hΔ
    exact h i
  · intro h i
    exact h (d.segments i) (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem mem_weakSupportMultiset_iff_exists_segment {r : ℕ} {d : Ordering r} {χ : WeakClass} :
    χ ∈ d.weakSupportMultiset ↔
      ∃ Δ ∈ List.ofFn d.segments, ∃ j < Δ.val.length, Δ.memberWeakClass j = χ := by
  rw [mem_weakSupportMultiset_iff]
  constructor
  · rintro ⟨i, j, hj⟩
    exact ⟨d.segments i, List.mem_ofFn.mpr ⟨i, rfl⟩, j, j.isLt, hj⟩
  · rintro ⟨Δ, hΔ, j, hj, hjχ⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hΔ
    exact ⟨i, ⟨j, hj⟩, hjχ⟩

theorem OccursOnlyAtEndpoint.exists_endpoint_class {r : ℕ} {d : Ordering r}
    {e : KPSegmentEndpoint} {χ : WeakClass}
    (hEndpoint : d.OccursOnlyAtEndpoint e χ) (hOccurs : χ ∈ d.weakSupportMultiset) :
    ∃ i : Fin d.length, e.weakClass (d.segments i) = χ := by
  obtain ⟨i, j, hj⟩ := mem_weakSupportMultiset_iff.mp hOccurs
  have he := hEndpoint i j j.isLt hj
  exact ⟨i, by simpa only [KPSegmentEndpoint.weakClass, ← he] using hj⟩

theorem HasOnlySingletonClass.eq_of_mem_weakSupportMultiset {r : ℕ} {d : Ordering r}
    {χ ξ : WeakClass} (h : d.HasOnlySingletonClass χ) (hξ : ξ ∈ d.weakSupportMultiset) :
    ξ = χ := by
  obtain ⟨i, j, hj⟩ := mem_weakSupportMultiset_iff.mp hξ
  obtain ⟨hl, hc⟩ := h i
  have hzero : (j : ℕ) = 0 := by
    have := j.isLt
    omega
  exact hj.symm.trans (by simpa only [hzero] using hc)

variable [NeZero n]

theorem HasOnlySingletonClass.isPairwiseWeaklyUnlinked {r : ℕ} {d : Ordering r}
    {χ : WeakClass} (h : d.HasOnlySingletonClass χ)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) :
    d.IsPairwiseWeaklyUnlinked := by
  intro i j _ hLink
  obtain ⟨hi, hχi⟩ := h i
  obtain ⟨hj, hχj⟩ := h j
  let Δ := d.segments i
  let Γ := d.segments j
  obtain ⟨k, hClass, _, _, hContain, _⟩ :=
    (Δ.isWeaklyLinked_iff_exists_offset hUnique Γ).mp hLink
  have hStarts : Δ.val.start = Γ.val.start + k := by
    apply Δ.weakClassAt_injective
    have he := hχi.trans hχj.symm
    simp only [KPCuspidalSegment.memberWeakClass_eq_weakClassAt, Nat.cast_zero, add_zero] at he
    exact he.trans (hClass Γ.val.start)
  exact hContain ⟨hStarts.le, by
    change Δ.val.length = 1 at hi
    change Γ.val.length = 1 at hj
    simp [hStarts, hi, hj]⟩

end KPMultisegmentOrdering

variable [NeZero n]
variable {R : KPSegmentRepresentationChoice hn hA K H c D ε}

omit [NeZero n] in
private theorem pair_supports_disjoint_of_singleton_class {a b r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (h : a + b = r) {A : 𝓡 a} {B : 𝓡 b} (χ : WeakClass)
    (hAonly : ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε A S → ∀ ξ ∈ S, ξ = χ)
    (hBaway : ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε B S → χ ∉ S) :
    KPWeakCuspidalSupportsDisjoint (hn := hn) (hA := hA) (BlockShape.ofPair a b ha hb h)
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h A B) := by
  intro i j hij S T hS hT ξ hξ hξ'
  change Fin 2 at i j
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact hBaway T hT (hAonly S hS ξ hξ ▸ hξ')
  · exact hBaway S hS (hAonly T hT ξ hξ' ▸ hξ)
  · exact hij rfl

/-- An irreducible product of singletons of one weak class has support disjoint from any
irreducible product of segments that omit that class. -/
theorem IsKPSubrepresentationAndReverseQuotient.isIrreducible_of_singleton_class
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPProductIrreducibilityCriterionFor hn hA K H c D ε)
    (hsupport : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hR : R.IsCoherent)
    (hSupport : ∀ Δ π, R Δ π →
      IsKPWeakCuspidalSupport hn hA K H c D ε π Δ.weakSupportMultiset)
    {a b r : ℕ} {ha : 0 < a} {hb : 0 < b} {h : a + b = r}
    {dA : Ordering a} {ωA : CenterChar a} {A : 𝓡 a} {B : 𝓡 b}
    {ω : CenterChar r} {X : 𝓡 r} (χ : WeakClass)
    (hMaps : IsKPSubrepresentationAndReverseQuotient hn hA ha hb h A B X ω)
    (hPure : dA.HasOnlySingletonClass χ) (hPA : dA.IsProductOf R ωA A)
    (hAIrr : letI := (D a).topology; A.obj.IsIrreducible)
    (hBIrr : letI := (D b).topology; B.obj.IsIrreducible)
    (hBaway : ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε B S → χ ∉ S)
    (hne : letI := (D r).topology; Nontrivial X.obj)
    (hfin : letI := (D r).topology; X.obj.HasFiniteLength) :
    letI := (D r).topology; X.obj.IsIrreducible := by
  have hAonly S (hS : IsKPWeakCuspidalSupport hn hA K H c D ε A S) :
      ∀ ξ ∈ S, ξ = χ := by
    rw [hPA.weakCuspidalSupport_eq_sum_of_subrepresentation hcalc ha hR hSupport hAIrr
      (SmoothRep.isSubrepresentation_self _) hS]
    exact fun _ hξ => hPure.eq_of_mem_weakSupportMultiset hξ
  exact hMaps.isIrreducible_of_disjoint hcrit hsupport hAIrr hBIrr
    (pair_supports_disjoint_of_singleton_class ha hb h χ hAonly hBaway) hne hfin

end Langlands.KazhdanPatterson
