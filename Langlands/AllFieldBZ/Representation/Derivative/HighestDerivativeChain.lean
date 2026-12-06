import Langlands.AllFieldBZ.Representation.Classification.SegmentContentShift
import Langlands.AllFieldBZ.Representation.Classification.MirabolicDerivativeContragredient
import Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearDerivativeCharacterTwist
import Langlands.Representation.Derivative.LevelCalculus

/-!
# Level sequences of multisegments and iterated derivative chains over local fields

For a multisegment `a` over a nonarchimedean local field of any characteristic,
`levelSequence a` lists the numbers `λ_j(a) = ∑_{Δ ∈ a, j < length Δ} rank Δ` for
`j` below the largest length of a segment of `a`. Its head is the total rank and its tail
is the level sequence of `a⁻`, the multisegment of the truncations `Δ⁻`. The predicate
`DerivativeChain T ψ s n W` asserts that the successive derivatives of `W` of the orders
listed by `s` are all defined and that the last one is nonzero. It is invariant under
isomorphism and under twists by `η ∘ det`, and it forces `W` to be nonzero. See the
paired Markdown.
-/

noncomputable section

open CategoryTheory

namespace Langlands.AllFieldBZ.Derivative.HighestDerivativeChain

open Langlands.GeneralLinear Langlands.HarmonicAnalysis LocalFieldPackage.TopologicalData
open Langlands.AllFieldBZ.Classification
open Langlands.AllFieldBZ.Derivative.CharacterTwist

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

/-! ## The level sequence of a multisegment -/

section Combinatorics

theorem lower_of_two_le {Δ : T.Segment.{uV, uF}} (h : 2 ≤ Δ.length) :
    SegmentContentShift.lower Δ = some ⟨Δ.base, Δ.length - 1, by omega⟩ := by
  simp [SegmentContentShift.lower, h]

theorem lower_of_not_two_le {Δ : T.Segment.{uV, uF}} (h : ¬ 2 ≤ Δ.length) :
    SegmentContentShift.lower Δ = none := by
  simp [SegmentContentShift.lower, h]

/-- `levelAt j a = ∑_{Δ ∈ a, j < length Δ} rank Δ`. -/
def levelAt (j : ℕ) (a : T.Multisegment.{uV, uF}) : ℕ :=
  (a.map fun Δ => if j < Δ.length then Δ.rank else 0).sum

/-- The largest length of a segment of `a`, and `0` for the empty multisegment. -/
def maxLength (a : T.Multisegment.{uV, uF}) : ℕ :=
  (a.map Segment.length).sup

/-- The level sequence `(λ_0(a), …, λ_(m-1)(a))`, with `m` the largest length. -/
def levelSequence (a : T.Multisegment.{uV, uF}) : List ℕ :=
  (List.range (maxLength a)).map fun j => levelAt j a

theorem levelAt_cons (j : ℕ) (Δ : T.Segment.{uV, uF}) (a : T.Multisegment.{uV, uF}) :
    levelAt j (Δ ::ₘ a) = (if j < Δ.length then Δ.rank else 0) + levelAt j a := by
  simp [levelAt]

theorem maxLength_cons (Δ : T.Segment.{uV, uF}) (a : T.Multisegment.{uV, uF}) :
    maxLength (Δ ::ₘ a) = max Δ.length (maxLength a) := by
  simp [maxLength]

/-- Truncating every segment shifts the levels by one. -/
theorem levelAt_lower (j : ℕ) (a : T.Multisegment.{uV, uF}) :
    levelAt j (a.filterMap SegmentContentShift.lower) = levelAt (j + 1) a := by
  induction a using Multiset.induction_on with
  | empty => simp [levelAt]
  | cons Δ a ih =>
    by_cases h : 2 ≤ Δ.length
    · rw [Multiset.filterMap_cons_some _ _ _ (lower_of_two_le h), levelAt_cons,
        levelAt_cons, ih]
      have hiff : j < Δ.length - 1 ↔ j + 1 < Δ.length := by omega
      show (if j < Δ.length - 1 then Δ.rank else 0) + levelAt (j + 1) a =
        (if j + 1 < Δ.length then Δ.rank else 0) + levelAt (j + 1) a
      simp only [hiff]
    · have hl : Δ.length = 1 := by have := Δ.length_pos; omega
      rw [Multiset.filterMap_cons_none _ _ (lower_of_not_two_le h), levelAt_cons, ih, hl]
      simp

/-- Truncating every segment lowers the largest length by one. -/
theorem maxLength_lower (a : T.Multisegment.{uV, uF}) :
    maxLength (a.filterMap SegmentContentShift.lower) = maxLength a - 1 := by
  induction a using Multiset.induction_on with
  | empty => simp [maxLength]
  | cons Δ a ih =>
    by_cases h : 2 ≤ Δ.length
    · rw [Multiset.filterMap_cons_some _ _ _ (lower_of_two_le h), maxLength_cons,
        maxLength_cons, ih]
      show max (Δ.length - 1) (maxLength a - 1) = max Δ.length (maxLength a) - 1
      omega
    · have hl : Δ.length = 1 := by have := Δ.length_pos; omega
      rw [Multiset.filterMap_cons_none _ _ (lower_of_not_two_le h), maxLength_cons, ih, hl]
      omega

theorem levelAt_zero (a : T.Multisegment.{uV, uF}) :
    levelAt 0 a = (a.map Segment.rank).sum := by
  unfold levelAt
  congr 1
  apply Multiset.map_congr rfl
  intro Δ _
  simp [Δ.length_pos]

theorem maxLength_pos {a : T.Multisegment.{uV, uF}} (h : a ≠ 0) : 0 < maxLength a := by
  obtain ⟨Δ, hΔ⟩ := Multiset.exists_mem_of_ne_zero h
  exact lt_of_lt_of_le Δ.length_pos (Multiset.le_sup (Multiset.mem_map_of_mem _ hΔ))

/-- The level sequence of a nonempty multisegment is its total rank followed by the
level sequence of `a⁻`. -/
theorem levelSequence_eq_cons {a : T.Multisegment.{uV, uF}} (h : a ≠ 0) :
    levelSequence a =
      (a.map Segment.rank).sum :: levelSequence (a.filterMap SegmentContentShift.lower) := by
  unfold levelSequence
  rw [maxLength_lower]
  obtain ⟨m, hm⟩ : ∃ m, maxLength a = m + 1 := ⟨maxLength a - 1, by
    have := maxLength_pos h; omega⟩
  rw [hm, List.range_succ_eq_map, List.map_cons, List.map_map, levelAt_zero,
    Nat.add_sub_cancel]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [levelAt_lower]

@[simp]
theorem levelSequence_zero : levelSequence (0 : T.Multisegment.{uV, uF}) = [] := by
  simp [levelSequence, maxLength]

end Combinatorics

/-! ## Iterated derivative chains -/

section Chain

/-- `DerivativeChain T ψ [k₁, …, k_r] n W`: the derivatives of `W` of orders
`k₁, k₂, …, k_r` can be taken successively (each order positive and at most the
current rank), and the final derivative is nonzero. -/
def DerivativeChain (T : F.TopologicalData)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology) :
    List ℕ → (n : ℕ) →
      (letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)) → Prop
  | [], _, W => Nontrivial W
  | k :: s, n, W => ∃ hk : 0 < k ∧ k ≤ n,
      DerivativeChain T ψ s (n - k)
        (letI := T.topology; (generalLinearDerivative.{uF, uV} T ψ n k hk.2).obj W)

variable (T) (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)

theorem derivativeChain_nil {n : ℕ}
    (W : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)) :
    DerivativeChain T ψ [] n W ↔ Nontrivial W := Iff.rfl

theorem derivativeChain_cons (k : ℕ) (s : List ℕ) {n : ℕ}
    (W : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)) :
    DerivativeChain T ψ (k :: s) n W ↔ ∃ hk : 0 < k ∧ k ≤ n,
      DerivativeChain T ψ s (n - k)
        (letI := T.topology; (generalLinearDerivative.{uF, uV} T ψ n k hk.2).obj W) :=
  Iff.rfl

/-- Derivative chains are invariant under isomorphism. -/
theorem derivativeChain_iff_of_iso (s : List ℕ) :
    letI := T.topology
    ∀ {n : ℕ} {A B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)} (_ : A ≅ B),
      DerivativeChain T ψ s n A ↔ DerivativeChain T ψ s n B := by
  let := T.topology
  induction s with
  | nil =>
    intro n A B e
    exact Langlands.Derivative.LevelCalculus.nontrivial_iff_of_iso e
  | cons k s ih =>
    intro n A B e
    rw [derivativeChain_cons, derivativeChain_cons]
    exact exists_congr fun hk => ih ((generalLinearDerivative.{uF, uV} T ψ n k hk.2).mapIso e)

/-- Derivative chains are invariant under the twist by `η ∘ det` for every smooth
character `η` of `Fˣ`. -/
theorem derivativeChain_twist_iff
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (s : List ℕ) :
    letI := T.topology
    ∀ {n : ℕ} (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)),
      DerivativeChain T ψ s n
          (A.twist (determinantCharacter T η n) (isOpen_ker_determinantCharacter T η n)) ↔
        DerivativeChain T ψ s n A := by
  let := T.topology
  induction s with
  | nil =>
    intro n A
    exact Iff.rfl
  | cons k s ih =>
    intro n A
    rw [derivativeChain_cons, derivativeChain_cons]
    refine exists_congr fun hk => ?_
    exact (derivativeChain_iff_of_iso T ψ s
      ((generalLinearDerivativeTwistIso.{uF, uV} T ψ η n k hk.2).app A)).trans (ih _)

/-- A positive-order derivative of a zero representation is zero. -/
theorem subsingleton_generalLinearDerivative {n k : ℕ} (hk : 0 < k ∧ k ≤ n) :
    letI := T.topology
    ∀ (W : SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)), Subsingleton W →
      Subsingleton ((generalLinearDerivative.{uF, uV} T ψ n k hk.2).obj W) := by
  let := T.topology
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  intro W hW
  rw [← MirabolicDerivativeContragredient.mirabolicDerivativeOfOrder_restriction ψ N k hk W]
  exact mirabolicDerivativeOfOrder_obj_subsingleton T ψ N k hk _ hW

/-- A representation with a derivative chain is nonzero. -/
theorem nontrivial_of_derivativeChain (s : List ℕ) :
    letI := T.topology
    ∀ {n : ℕ} (W : SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)),
      DerivativeChain T ψ s n W → Nontrivial W := by
  let := T.topology
  induction s with
  | nil =>
    intro n W h
    exact h
  | cons k s ih =>
    intro n W h
    obtain ⟨hk, h⟩ := h
    have hD := ih _ h
    by_contra hW
    rw [not_nontrivial_iff_subsingleton] at hW
    have := subsingleton_generalLinearDerivative T ψ hk W hW
    exact not_subsingleton _ this

end Chain

end Langlands.AllFieldBZ.Derivative.HighestDerivativeChain
