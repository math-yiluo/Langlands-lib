import Langlands.Covering.KazhdanPatterson.KPMultisegmentEndpointOrder
import Langlands.Covering.KazhdanPatterson.KPMultisegmentUnlinkedReversal
import Langlands.Covering.KazhdanPatterson.KPSegmentExtremalTruncation

/-!
# Selection and removal of an extreme endpoint

A nonempty enumeration has a weak class whose occurrences are all initial, and one
whose occurrences are all final. Removing such an endpoint from a shortest segment
carrying it preserves pairwise weak unlinking.
-/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

noncomputable section

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection
    ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

private abbrev Segment := KPCuspidalSegment.{u, u} hn hA K H c D ε
private abbrev SegmentOrdering := KPMultisegmentOrdering.{u, u} hn hA K H c D ε

local notation "Seg" => (Segment (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε))
local notation "Ordering" => (SegmentOrdering (hn := hn) (hA := hA) (K := K) (H := H) (c := c)
  (D := D) (ε := ε))
local notation "WeakClass" => KPWeakClass hn K H c D ε

/-- The first or last endpoint of a segment. -/
inductive KPSegmentEndpoint
  | first
  | last

namespace KPSegmentEndpoint

/-- The member index at the specified endpoint. -/
def offset (e : KPSegmentEndpoint) (Δ : Seg) : ℕ :=
  match e with
  | .first => 0
  | .last => Δ.val.length - 1

omit [NeZero n] in
theorem offset_lt_length (e : KPSegmentEndpoint) (Δ : Seg) : e.offset Δ < Δ.val.length := by
  have h := Δ.val.length_pos
  cases e <;> simp only [offset] <;> omega

/-- The weak class of the member at the specified endpoint. -/
def weakClass (e : KPSegmentEndpoint) (Δ : Seg) : WeakClass :=
  Δ.memberWeakClass (e.offset Δ)

/-- Remove the specified endpoint, leaving a nonempty segment. -/
def truncate (e : KPSegmentEndpoint) (Δ : Seg) (hLong : 1 < Δ.val.length) : Seg :=
  match e with
  | .first => Δ.terminal 1 hLong
  | .last => Δ.initial (Δ.val.length - 1) (Nat.sub_pos_of_lt hLong)

/-- The singleton separated from a segment at the specified endpoint. -/
def singleton (e : KPSegmentEndpoint) (Δ : Seg) : Seg :=
  match e with
  | .first => Δ.initial 1 Nat.one_pos
  | .last => Δ.terminal (Δ.val.length - 1) (Nat.sub_lt Δ.val.length_pos Nat.one_pos)

omit [NeZero n] in
theorem singleton_length (e : KPSegmentEndpoint) (Δ : Seg) :
    (e.singleton Δ).val.length = 1 := by
  have h := Δ.val.length_pos
  cases e
  · rfl
  · change Δ.val.length - (Δ.val.length - 1) = 1
    omega

omit [NeZero n] in
theorem singleton_memberWeakClass_zero (e : KPSegmentEndpoint) (Δ : Seg) :
    (e.singleton Δ).memberWeakClass 0 = e.weakClass Δ := by
  cases e
  · rfl
  · simp only [singleton, weakClass, offset, KPCuspidalSegment.memberWeakClass_eq_weakClassAt,
      KPCuspidalSegment.weakClassAt_terminal, Nat.cast_zero, add_zero]
    rfl

omit [NeZero n] in
theorem singleton_degree_add_truncate_degree (e : KPSegmentEndpoint) (Δ : Seg)
    (hLong : 1 < Δ.val.length) :
    (e.singleton Δ).val.degree + (e.truncate Δ hLong).val.degree = Δ.val.degree := by
  cases e
  · exact Δ.val.initial_degree_add_terminal_degree 1 Nat.one_pos hLong
  · rw [Nat.add_comm]
    exact Δ.val.initial_degree_add_terminal_degree (Δ.val.length - 1)
      (Nat.sub_pos_of_lt hLong) (Nat.sub_lt Δ.val.length_pos Nat.one_pos)

/-- The nonempty remainder has no member with the weak class of the removed endpoint. -/
theorem truncate_memberWeakClass_ne (e : KPSegmentEndpoint) (Δ : Seg)
    (hLong : 1 < Δ.val.length) {j : ℕ} (hj : j < (e.truncate Δ hLong).val.length) :
    (e.truncate Δ hLong).memberWeakClass j ≠ e.weakClass Δ := by
  intro h
  cases e
  · have hShift : (Δ.terminal 1 hLong).memberWeakClass j = Δ.memberWeakClass (1 + j) := by
      rw [KPCuspidalSegment.memberWeakClass_eq_weakClassAt,
        KPCuspidalSegment.weakClassAt_terminal, KPCuspidalSegment.memberWeakClass_eq_weakClassAt]
      congr 1
      change Δ.val.start + (1 : ℤ) + (j : ℤ) = Δ.val.start + ((1 + j : ℕ) : ℤ)
      push_cast
      omega
    have h' : (Δ.terminal 1 hLong).memberWeakClass j = Δ.memberWeakClass 0 := h
    have := Δ.eq_of_memberWeakClass_eq (hShift.symm.trans h')
    omega
  · have h' : Δ.memberWeakClass j = Δ.memberWeakClass (Δ.val.length - 1) := h
    have := Δ.eq_of_memberWeakClass_eq h'
    change j < Δ.val.length - 1 at hj
    omega

/-- Truncating a shortest segment at the selected endpoint preserves weak unlinking. -/
theorem not_isWeaklyLinked_truncate (e : KPSegmentEndpoint)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ Γ : Seg} (hLong : 1 < Δ.val.length) (hUn : ¬ Δ.IsWeaklyLinked Γ)
    (hShortest : e.weakClass Δ = e.weakClass Γ → Δ.val.length ≤ Γ.val.length) :
    ¬ (e.truncate Δ hLong).IsWeaklyLinked Γ := by
  cases e
  · exact KPCuspidalSegment.not_isWeaklyLinked_terminal_one hUnique hLong hUn hShortest
  · exact KPCuspidalSegment.not_isWeaklyLinked_initial_pred hUnique hLong hUn hShortest

end KPSegmentEndpoint

theorem KPCuspidalSegment.IsWeaklyLinked.symm
    {Δ Γ : Seg} (h : Δ.IsWeaklyLinked Γ)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) : Γ.IsWeaklyLinked Δ := by
  obtain ⟨k, hClass, hTouch₁, hTouch₂, hContain₁, hContain₂⟩ :=
    (Δ.isWeaklyLinked_iff_exists_offset hUnique Γ).mp h
  refine (Γ.isWeaklyLinked_iff_exists_offset hUnique Δ).mpr ⟨-k, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    simpa using (hClass (y + -k)).symm
  · omega
  · omega
  · omega
  · omega

namespace KPMultisegmentOrdering

variable {r : ℕ}

/-- Every occurrence of `χ` in the enumeration is at the specified endpoint. -/
def OccursOnlyAtEndpoint (d : Ordering r) (e : KPSegmentEndpoint) (χ : WeakClass) : Prop :=
  ∀ i j, j < (d.segments i).val.length →
    (d.segments i).memberWeakClass j = χ → j = e.offset (d.segments i)

/-- An extreme first or last endpoint class occurs only at that kind of endpoint. -/
theorem exists_occursOnlyAtEndpoint (d : Ordering r) (hLength : 0 < d.length)
    (e : KPSegmentEndpoint) :
    ∃ i : Fin d.length, d.OccursOnlyAtEndpoint e (e.weakClass (d.segments i)) := by
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  let i₀ : Fin d.length := ⟨0, hLength⟩
  have hNonempty : (Finset.univ : Finset (Fin d.length)).Nonempty :=
    ⟨i₀, Finset.mem_univ _⟩
  cases e
  · obtain ⟨i, _, hi⟩ :=
      Finset.exists_max_image Finset.univ (fun j => segmentFirstMemberNorm a (d.segments j))
        hNonempty
    refine ⟨i, fun j k _ h => ?_⟩
    change k = 0
    by_contra hk
    have hNorm := KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq h a
    have hlt := (d.segments j).memberScalarNorm_strictAnti a ha (Nat.pos_of_ne_zero hk)
    exact (not_lt_of_ge (hi j (Finset.mem_univ _))) (hNorm.symm.trans_lt hlt)
  · obtain ⟨i, _, hi⟩ :=
      Finset.exists_min_image Finset.univ (fun j => segmentLastMemberNorm a (d.segments j))
        hNonempty
    refine ⟨i, fun j k hk h => ?_⟩
    change k = (d.segments j).val.length - 1
    by_contra hne
    have hlt : k < (d.segments j).val.length - 1 := by omega
    have hNorm := KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq h a
    have hStrict := (d.segments j).memberScalarNorm_strictAnti a ha hlt
    exact (not_lt_of_ge (hi j (Finset.mem_univ _))) (hStrict.trans_eq hNorm)

omit [NeZero n] in
/-- Among the segments having the given endpoint class, one has minimal length. -/
theorem exists_shortest_segment_at_endpoint {d : Ordering r} (e : KPSegmentEndpoint) {χ : WeakClass}
    (hOccurs : ∃ i : Fin d.length, e.weakClass (d.segments i) = χ) :
    ∃ i : Fin d.length, e.weakClass (d.segments i) = χ ∧
      ∀ j : Fin d.length, e.weakClass (d.segments j) = χ →
        (d.segments i).val.length ≤ (d.segments j).val.length := by
  classical
  let s := Finset.univ.filter (fun i : Fin d.length => e.weakClass (d.segments i) = χ)
  obtain ⟨i₀, hi₀⟩ := hOccurs
  have hNonempty : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun j => (d.segments j).val.length) hNonempty
  exact ⟨i, (Finset.mem_filter.mp hi).2,
    fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩

theorem isPairwiseWeaklyUnlinked_iff_pairwise {d : Ordering r}
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) :
    d.IsPairwiseWeaklyUnlinked ↔ (List.ofFn d.segments).Pairwise (fun A B => ¬ A.IsWeaklyLinked B) := by
  rw [List.pairwise_ofFn]
  refine ⟨fun h i j hij => h i j hij.ne, fun h i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h hlt
  · exact fun hLink => h hgt (hLink.symm hUnique)

theorem ofList_isPairwiseWeaklyUnlinked_iff_pairwise
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) (l : List Seg) :
    (ofList l).IsPairwiseWeaklyUnlinked ↔ l.Pairwise (fun A B => ¬ A.IsWeaklyLinked B) := by
  rw [isPairwiseWeaklyUnlinked_iff_pairwise hUnique]
  change (List.ofFn l.get).Pairwise _ ↔ _
  rw [List.ofFn_get]

/-- Moving a selected occurrence to the front exposes a weakly unlinked list of
untouched segments. The list remains weakly unlinked when the selected segment
is replaced by its nonempty truncation at a shortest matching endpoint. -/
theorem IsPairwiseWeaklyUnlinked.exists_cons_perm_of_shortest_at_endpoint
    {d : Ordering r} (hUn : d.IsPairwiseWeaklyUnlinked)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) (e : KPSegmentEndpoint)
    (i : Fin d.length)
    (hShortest : ∀ j, e.weakClass (d.segments i) = e.weakClass (d.segments j) →
      (d.segments i).val.length ≤ (d.segments j).val.length) :
    ∃ l : List Seg, (List.ofFn d.segments).Perm (d.segments i :: l) ∧
      (ofList l).IsPairwiseWeaklyUnlinked ∧
      ∀ hLong : 1 < (d.segments i).val.length,
        (ofList (e.truncate (d.segments i) hLong :: l)).IsPairwiseWeaklyUnlinked := by
  classical
  let Δ := d.segments i
  have hMem : Δ ∈ List.ofFn d.segments := List.mem_ofFn.mpr ⟨i, rfl⟩
  let l := (List.ofFn d.segments).erase Δ
  have hp : (List.ofFn d.segments).Perm (Δ :: l) := List.perm_cons_erase hMem
  have hList := (isPairwiseWeaklyUnlinked_iff_pairwise hUnique).mp hUn
  have hCons : (Δ :: l).Pairwise (fun A B => ¬ A.IsWeaklyLinked B) :=
    (hp.pairwise_iff (fun {_ _} h hLink => h (hLink.symm hUnique))).mp hList
  obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hCons
  refine ⟨l, hp, (ofList_isPairwiseWeaklyUnlinked_iff_pairwise hUnique l).mpr hTail,
    fun hLong => ?_⟩
  apply (ofList_isPairwiseWeaklyUnlinked_iff_pairwise hUnique _).mpr
  refine List.pairwise_cons.mpr ⟨fun Γ hΓ => ?_, hTail⟩
  have hOrig : Γ ∈ List.ofFn d.segments := hp.mem_iff.mpr (List.mem_cons_of_mem _ hΓ)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hOrig
  exact e.not_isWeaklyLinked_truncate hUnique hLong (hHead _ hΓ) (hShortest j)

end KPMultisegmentOrdering

end

end Langlands.KazhdanPatterson
