import Langlands.Covering.KazhdanPatterson.KPSegmentUnlinkedCases
import Langlands.Covering.KazhdanPatterson.KPSegmentWeakLinkOrientation

/-! # Weak unlinking after shortening a shortest segment at a common endpoint -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection
    ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

namespace KPCuspidalSegment

omit [NeZero n] in
/-- The weak classes of the line of `Γ` agree with those of the line of `Δ` after shifting
the coordinates of `Γ` by `k`. The resulting intervals overlap or are adjacent, and neither
interval is contained in the other. -/
def IsWeaklyLinkedAtOffset (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (k : ℤ) : Prop :=
  (∀ y : ℤ, Γ.weakClassAt y = Δ.weakClassAt (y + k)) ∧
    Δ.val.start ≤ Γ.val.start + k + Γ.val.length ∧
    Γ.val.start + k ≤ Δ.val.start + Δ.val.length ∧
    ¬ (Δ.val.start ≤ Γ.val.start + k ∧
      Γ.val.start + k + Γ.val.length ≤ Δ.val.start + Δ.val.length) ∧
    ¬ (Γ.val.start + k ≤ Δ.val.start ∧
      Δ.val.start + Δ.val.length ≤ Γ.val.start + k + Γ.val.length)

omit [NeZero n] in
private theorem weakClassAt_start_eq_of_weakLabel_eq {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ.weakLabel = Γ.weakLabel) :
    Δ.weakClassAt Δ.val.start = Γ.weakClassAt Γ.val.start := by
  have hzero : Δ.memberWeakClass 0 = Γ.memberWeakClass 0 := congrArg Prod.snd h
  simpa only [KPCuspidalSegment.memberWeakClass_eq_weakClassAt, Nat.cast_zero, add_zero] using hzero

omit [NeZero n] in
private theorem weakClassAt_eq_of_common_line
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ Γ Ξ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {a b k : ℤ}
    (hΔ : Δ.weakClassAt Δ.val.start = Ξ.weakClassAt a)
    (hΓ : Γ.weakClassAt Γ.val.start = Ξ.weakClassAt b)
    (hk : k = b - a + Δ.val.start - Γ.val.start) (y : ℤ) :
    Γ.weakClassAt y = Δ.weakClassAt (y + k) := by
  have hΓy := weakClassAt_add_of_eq hUnique hΓ (y - Γ.val.start)
  have hΔy := weakClassAt_add_of_eq hUnique hΔ (y + k - Δ.val.start)
  have hy : Γ.val.start + (y - Γ.val.start) = y := by omega
  have hShift : b + (y - Γ.val.start) = a + (y + k - Δ.val.start) := by omega
  have hArg : Δ.val.start + (y + k - Δ.val.start) = y + k := by omega
  exact (congrArg Γ.weakClassAt hy).symm.trans
    (hΓy.trans ((congrArg Ξ.weakClassAt hShift).trans
      (hΔy.symm.trans (congrArg Δ.weakClassAt hArg))))

private theorem preceding_intervals_transport
    {a b a' b' : ℤ} {l m l' m' : ℕ} (hL : l = l') (hM : m = m')
    (hStart : a' < b') (hEnd : a' + l' < b' + m') (hTouch : b' ≤ a' + l') :
    let k := b' - a' + a - b
    a < b + k ∧ a + l < b + k + m ∧ b + k ≤ a + l := by
  dsimp only
  exact ⟨by omega, by omega, by omega⟩

omit [NeZero n] in
private theorem exists_offset_of_preceding_labels
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) {Δ Γ Ξ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (b : ℤ) (l : ℕ) (hl : 0 < l)
    (hΔLabel : Δ.weakLabel = Ξ.weakLabel)
    (hΓLabel : Γ.weakLabel = (Ξ.interval b l hl).weakLabel)
    (hStart : Ξ.val.start < b) (hEnd : Ξ.val.start + Ξ.val.length < b + l)
    (hTouch : b ≤ Ξ.val.start + Ξ.val.length) :
    ∃ k : ℤ,
      (∀ y : ℤ, Γ.weakClassAt y = Δ.weakClassAt (y + k)) ∧
      Δ.val.start < Γ.val.start + k ∧
      Δ.val.start + Δ.val.length < Γ.val.start + k + Γ.val.length ∧
      Γ.val.start + k ≤ Δ.val.start + Δ.val.length := by
  have hΔLen : Δ.val.length = Ξ.val.length := congrArg Prod.fst hΔLabel
  have hΓLen : Γ.val.length = l := congrArg Prod.fst hΓLabel
  have hΔClass : Δ.weakClassAt Δ.val.start = Ξ.weakClassAt Ξ.val.start :=
    weakClassAt_start_eq_of_weakLabel_eq (Δ := Δ) (Γ := Ξ) hΔLabel
  have hΓClass' : Γ.weakClassAt Γ.val.start =
      (Ξ.interval b l hl).weakClassAt (Ξ.interval b l hl).val.start :=
    weakClassAt_start_eq_of_weakLabel_eq (Δ := Γ) (Γ := Ξ.interval b l hl) hΓLabel
  have hΞClass : (Ξ.interval b l hl).weakClassAt (Ξ.interval b l hl).val.start =
      Ξ.weakClassAt b := rfl
  have hΓClass : Γ.weakClassAt Γ.val.start = Ξ.weakClassAt b :=
    hΓClass'.trans hΞClass
  let k := b - Ξ.val.start + Δ.val.start - Γ.val.start
  have hk : k = b - Ξ.val.start + Δ.val.start - Γ.val.start := rfl
  have hBounds := preceding_intervals_transport (a := Δ.val.start) (b := Γ.val.start)
    hΔLen hΓLen hStart hEnd hTouch
  exact ⟨k, weakClassAt_eq_of_common_line hUnique (Δ := Δ) (Γ := Γ) (Ξ := Ξ)
    (a := Ξ.val.start) (b := b) (k := k) hΔClass hΓClass hk, hBounds⟩

private theorem weakLabel_eq_of_isWeaklyEquivalent_of_support_eq
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) {Δ δ Ξ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (hWeak : Δ.IsWeaklyEquivalent δ) (hSupp : Ξ.val.support = δ.val.support) :
    Δ.weakLabel = Ξ.weakLabel := by
  have hWeakLabel : Δ.weakLabel = δ.weakLabel :=
    (weakLabel_eq_iff (fun A B hr hw => hUnique.exponent_eq_of_isBaseWeaklyEquivalent A B hr hw)
      Δ δ).mpr hWeak
  exact hWeakLabel.trans ((weakLabel_eq_of_support_eq (Δ := Ξ) (Δ' := δ) hSupp).symm)

/-- Weak precedence has an aligned presentation with strictly increasing initial and
terminal coordinates. -/
private theorem WeaklyPrecedes.exists_offset
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ.WeaklyPrecedes Γ) :
    ∃ k : ℤ,
      (∀ y : ℤ, Γ.weakClassAt y = Δ.weakClassAt (y + k)) ∧
      Δ.val.start < Γ.val.start + k ∧
      Δ.val.start + Δ.val.length < Γ.val.start + k + Γ.val.length ∧
      Γ.val.start + k ≤ Δ.val.start + Δ.val.length := by
  rcases h with ⟨δ, hWeak, -, Ξ, b, l, hl, hδ, hΓ, hStart, hEnd, hTouch⟩
  have hΔLabel := weakLabel_eq_of_isWeaklyEquivalent_of_support_eq hUnique
    (Δ := Δ) (δ := δ) (Ξ := Ξ) hWeak hδ
  have hΓLabel : Γ.weakLabel = (Ξ.interval b l hl).weakLabel :=
    (weakLabel_eq_of_support_eq (Δ := Ξ.interval b l hl) (Δ' := Γ) hΓ).symm
  exact exists_offset_of_preceding_labels hUnique (Δ := Δ) (Γ := Γ) (Ξ := Ξ)
    b l hl hΔLabel hΓLabel hStart hEnd hTouch

/-- Weak linkage is equivalent to linkage of two intervals in aligned weak coordinates. -/
theorem isWeaklyLinked_iff_exists_offset
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.IsWeaklyLinked Γ ↔ ∃ k : ℤ, Δ.IsWeaklyLinkedAtOffset Γ k := by
  constructor
  · intro h
    have hΔ := Δ.val.length_pos
    have hΓ := Γ.val.length_pos
    rcases h.weaklyPrecedes_or_weaklyPrecedes hUnique with hprec | hprec
    · obtain ⟨k, hcls, hstart, hend, htouch⟩ := hprec.exists_offset hUnique
      exact ⟨k, hcls, by omega, htouch, by omega, by omega⟩
    · obtain ⟨k, hcls, hstart, hend, htouch⟩ := hprec.exists_offset hUnique
      refine ⟨-k, fun y => ?_, by omega, by omega, by omega, by omega⟩
      have h := hcls (y + -k)
      rw [show y + -k + k = y by omega] at h
      exact h.symm
  · rintro ⟨k, hcls, ht₁, ht₂, hn₁, hn₂⟩
    let ξ := Γ.interval (Δ.val.start - k) Δ.val.length Δ.val.length_pos
    refine ⟨ξ, ?_, ?_⟩
    · apply (Δ.weakLabel_eq_iff hUnique.exponent_eq_of_isBaseWeaklyEquivalent ξ).mp
      refine Prod.ext rfl ?_
      change Δ.memberWeakClass 0 = ξ.memberWeakClass 0
      simp only [KPCuspidalSegment.memberWeakClass_eq_weakClassAt, Nat.cast_zero, add_zero]
      change Δ.weakClassAt Δ.val.start = Γ.weakClassAt (Δ.val.start - k)
      have h := hcls (Δ.val.start - k)
      rw [Int.sub_add_cancel] at h
      exact h.symm
    · exact Γ.isLinked_interval _ _ Δ.val.length_pos
        (by omega) (by omega) (by omega) (by omega)

/-- Dropping the initial member of `Δ` preserves weak unlinking with `Γ` if `Δ` is no
longer than `Γ` whenever they share the initial weak class. -/
theorem not_isWeaklyLinked_terminal_one
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hLong : 1 < Δ.val.length) (hUn : ¬ Δ.IsWeaklyLinked Γ)
    (hShortest : Δ.memberWeakClass 0 = Γ.memberWeakClass 0 → Δ.val.length ≤ Γ.val.length) :
    ¬ (Δ.terminal 1 hLong).IsWeaklyLinked Γ := by
  intro h
  obtain ⟨k, hcls, ht₁, ht₂, hn₁, hn₂⟩ :=
    ((Δ.terminal 1 hLong).isWeaklyLinked_iff_exists_offset hUnique Γ).mp h
  have hstart : (Δ.terminal 1 hLong).val.start = Δ.val.start + 1 := rfl
  have hlen : (Δ.terminal 1 hLong).val.length = Δ.val.length - 1 := rfl
  by_cases hContained : Δ.val.start ≤ Γ.val.start + k ∧
      Γ.val.start + k + Γ.val.length ≤ Δ.val.start + Δ.val.length
  · have hEq : Γ.val.start + k = Δ.val.start := by omega
    have hHead : Δ.memberWeakClass 0 = Γ.memberWeakClass 0 := by
      simp only [KPCuspidalSegment.memberWeakClass_eq_weakClassAt, Nat.cast_zero, add_zero]
      have h := hcls Γ.val.start
      rw [hEq, KPCuspidalSegment.weakClassAt_terminal] at h
      exact h.symm
    have hLength := hShortest hHead
    omega
  · exact hUn ((Δ.isWeaklyLinked_iff_exists_offset hUnique Γ).mpr
      ⟨k, hcls, by omega, by omega, hContained, by omega⟩)

/-- Dropping the final member of `Δ` preserves weak unlinking with `Γ` if `Δ` is no
longer than `Γ` whenever they share the final weak class. -/
theorem not_isWeaklyLinked_initial_pred
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hLong : 1 < Δ.val.length) (hUn : ¬ Δ.IsWeaklyLinked Γ)
    (hShortest : Δ.memberWeakClass (Δ.val.length - 1) = Γ.memberWeakClass (Γ.val.length - 1) →
      Δ.val.length ≤ Γ.val.length) :
    ¬ (Δ.initial (Δ.val.length - 1) (Nat.sub_pos_of_lt hLong)).IsWeaklyLinked Γ := by
  let Δ' := Δ.initial (Δ.val.length - 1) (Nat.sub_pos_of_lt hLong)
  intro h
  obtain ⟨k, hcls, ht₁, ht₂, hn₁, hn₂⟩ := (Δ'.isWeaklyLinked_iff_exists_offset hUnique Γ).mp h
  have hstart : Δ'.val.start = Δ.val.start := rfl
  have hlen : Δ'.val.length = Δ.val.length - 1 := rfl
  have hΓ := Γ.val.length_pos
  by_cases hContained : Δ.val.start ≤ Γ.val.start + k ∧
      Γ.val.start + k + Γ.val.length ≤ Δ.val.start + Δ.val.length
  · have hEq : Γ.val.start + (Γ.val.length - 1 : ℕ) + k =
        Δ.val.start + (Δ.val.length - 1 : ℕ) := by omega
    have hLast : Δ.memberWeakClass (Δ.val.length - 1) = Γ.memberWeakClass (Γ.val.length - 1) := by
      simp only [KPCuspidalSegment.memberWeakClass_eq_weakClassAt]
      have h : Γ.weakClassAt (Γ.val.start + (Γ.val.length - 1 : ℕ)) =
          Δ.weakClassAt (Γ.val.start + (Γ.val.length - 1 : ℕ) + k) := hcls _
      exact (h.trans (congrArg Δ.weakClassAt hEq)).symm
    have hLength := hShortest hLast
    omega
  · exact hUn ((Δ.isWeaklyLinked_iff_exists_offset hUnique Γ).mpr
      ⟨k, hcls, by omega, by omega, hContained, by omega⟩)

end KPCuspidalSegment

end Langlands.KazhdanPatterson
