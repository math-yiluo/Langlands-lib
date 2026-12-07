import Langlands.Covering.KazhdanPatterson.KPSegmentCommutation

/-! # Commutation of separated segments

For a cuspidal segment `Δ = [a, b]_ρ`, `Δ.weakClassAt x` is the weak class of the twist `ρν_ρ^x`
at an integer coordinate `x`. Two cuspidal segments are separated (`KPCuspidalSegment.AreSeparated`)
when no member of either has the weak class of a member of the other or of one of its two
neighbours `ρν_ρ^{a-1}`, `ρν_ρ^{b+1}`. Separation passes to initial and terminal subsegments, and it
gives the avoidance hypothesis of the peeling step. By induction on the sum of the lengths,
peeling the first member off a segment of length at least two, separated segments of the same
rank commute (`KPProductCalculus.segmentsCommute_of_areSeparated`), provided separated segments of
length one commute. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

omit [NeZero n] in
/-- `kpWeakClassOf` depends only on the representation. -/
theorem kpWeakClassOf_eq_of_eq {s : ℕ}
    {π π' : KPGenuineSmoothRep.{u, u} ((K s).pointwiseMul (determinantTwist H c))
      (D s).topology ε}
    (h : π = π') (hπ : letI := (D s).topology; π.obj.IsIrreducible)
    (hπ' : letI := (D s).topology; π'.obj.IsIrreducible) :
    kpWeakClassOf hn K H c D ε π hπ = kpWeakClassOf hn K H c D ε π' hπ' := by
  subst h
  rfl

/-- The weak class of the twist `ρν_ρ^x` of the base `ρ` of a cuspidal segment `Δ` at an integer
coordinate `x`: the member of the one-member segment `[x, x]_ρ`. -/
def KPCuspidalSegment.weakClassAt (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (x : ℤ) :
    KPWeakClass hn K H c D ε :=
  (Δ.interval x 1 Nat.one_pos).memberWeakClass 0

omit [NeZero n] in
set_option maxHeartbeats 600000 in
/-- The twist of the base of `Δ` at natural offset `i` has the weak class of `ρν_ρ^{a+i}`. -/
theorem KPCuspidalSegment.memberWeakClass_eq_weakClassAt
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (i : ℕ) :
    Δ.memberWeakClass i = Δ.weakClassAt (Δ.val.start + i) := by
  unfold KPCuspidalSegment.weakClassAt KPCuspidalSegment.memberWeakClass
  apply kpWeakClassOf_eq_of_eq
  show (letI := (D Δ.val.rank).topology; Δ.val.member i) =
    (Δ.interval _ 1 Nat.one_pos).val.member 0
  simp only [KPSegment.member, KPCuspidalSegment.interval, Int.cast_add, Int.cast_natCast]
  congr 3
  simp

omit [NeZero n] in
/-- An initial subsegment has the twists of `Δ`. -/
theorem KPCuspidalSegment.weakClassAt_initial (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {q : ℕ} (hq : 0 < q) (x : ℤ) : (Δ.initial q hq).weakClassAt x = Δ.weakClassAt x :=
  rfl

omit [NeZero n] in
/-- A terminal subsegment has the twists of `Δ`. -/
theorem KPCuspidalSegment.weakClassAt_terminal (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {q : ℕ} (hq : q < Δ.val.length) (x : ℤ) :
    (Δ.terminal q hq).weakClassAt x = Δ.weakClassAt x :=
  rfl

/-- `Δ₂` is separated from `Δ₁ = [a, b]_ρ`: no member `ρ'ν_{ρ'}^y` of `Δ₂` has the weak class of
`ρν_ρ^x` for an integer `x` with `a - 1 ≤ x ≤ b + 1`. -/
def KPCuspidalSegment.IsSeparatedFrom (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Prop :=
  ∀ x y : ℤ, Δ₁.val.start - 1 ≤ x → x ≤ Δ₁.val.start + Δ₁.val.length →
    Δ₂.val.start ≤ y → y < Δ₂.val.start + Δ₂.val.length → Δ₂.weakClassAt y ≠ Δ₁.weakClassAt x

/-- Two cuspidal segments are separated when each is separated from the other. -/
def KPCuspidalSegment.AreSeparated (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) : Prop :=
  Δ₁.IsSeparatedFrom Δ₂ ∧ Δ₂.IsSeparatedFrom Δ₁

omit [NeZero n] in
/-- Separation is symmetric. -/
theorem KPCuspidalSegment.AreSeparated.symm {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (h : Δ₁.AreSeparated Δ₂) : Δ₂.AreSeparated Δ₁ :=
  ⟨h.2, h.1⟩

omit [NeZero n] in
/-- Separation from `Δ₁` implies separation from an initial subsegment of `Δ₁`. -/
theorem KPCuspidalSegment.IsSeparatedFrom.initial_left
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ₁.IsSeparatedFrom Δ₂) {q : ℕ}
    (hq : 0 < q) (hqm : q ≤ Δ₁.val.length) : (Δ₁.initial q hq).IsSeparatedFrom Δ₂ := by
  intro x y hx hx' hy hy'
  have hs : (Δ₁.initial q hq).val.start = Δ₁.val.start := rfl
  have hl : (Δ₁.initial q hq).val.length = q := rfl
  rw [KPCuspidalSegment.weakClassAt_initial]
  exact h x y (by omega) (by omega) hy hy'

omit [NeZero n] in
/-- Separation from `Δ₁` implies separation from a terminal subsegment of `Δ₁`. -/
theorem KPCuspidalSegment.IsSeparatedFrom.terminal_left
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ₁.IsSeparatedFrom Δ₂) {q : ℕ}
    (hq : q < Δ₁.val.length) : (Δ₁.terminal q hq).IsSeparatedFrom Δ₂ := by
  intro x y hx hx' hy hy'
  have hs : (Δ₁.terminal q hq).val.start = Δ₁.val.start + q := rfl
  have hl : (Δ₁.terminal q hq).val.length = Δ₁.val.length - q := rfl
  rw [KPCuspidalSegment.weakClassAt_terminal]
  exact h x y (by omega) (by omega) hy hy'

omit [NeZero n] in
/-- An initial subsegment of a segment separated from `Δ₂` is separated from `Δ₂`. -/
theorem KPCuspidalSegment.IsSeparatedFrom.initial_right
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ₂.IsSeparatedFrom Δ₁) {q : ℕ}
    (hq : 0 < q) (hqm : q ≤ Δ₁.val.length) : Δ₂.IsSeparatedFrom (Δ₁.initial q hq) := by
  intro x y hx hx' hy hy'
  have hs : (Δ₁.initial q hq).val.start = Δ₁.val.start := rfl
  have hl : (Δ₁.initial q hq).val.length = q := rfl
  rw [KPCuspidalSegment.weakClassAt_initial]
  exact h x y hx hx' (by omega) (by omega)

omit [NeZero n] in
/-- A terminal subsegment of a segment separated from `Δ₂` is separated from `Δ₂`. -/
theorem KPCuspidalSegment.IsSeparatedFrom.terminal_right
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ₂.IsSeparatedFrom Δ₁) {q : ℕ}
    (hq : q < Δ₁.val.length) : Δ₂.IsSeparatedFrom (Δ₁.terminal q hq) := by
  intro x y hx hx' hy hy'
  have hs : (Δ₁.terminal q hq).val.start = Δ₁.val.start + q := rfl
  have hl : (Δ₁.terminal q hq).val.length = Δ₁.val.length - q := rfl
  rw [KPCuspidalSegment.weakClassAt_terminal]
  exact h x y hx hx' (by omega) (by omega)

omit [NeZero n] in
/-- An initial subsegment of `Δ₁` and `Δ₂` are separated if `Δ₁` and `Δ₂` are. -/
theorem KPCuspidalSegment.AreSeparated.initial
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ₁.AreSeparated Δ₂) {q : ℕ}
    (hq : 0 < q) (hqm : q ≤ Δ₁.val.length) : (Δ₁.initial q hq).AreSeparated Δ₂ :=
  ⟨h.1.initial_left hq hqm, h.2.initial_right hq hqm⟩

omit [NeZero n] in
/-- A terminal subsegment of `Δ₁` and `Δ₂` are separated if `Δ₁` and `Δ₂` are. -/
theorem KPCuspidalSegment.AreSeparated.terminal
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ₁.AreSeparated Δ₂) {q : ℕ}
    (hq : q < Δ₁.val.length) : (Δ₁.terminal q hq).AreSeparated Δ₂ :=
  ⟨h.1.terminal_left hq, h.2.terminal_right hq⟩

omit [NeZero n] in
/-- If `Δ₂` is separated from `Δ₁ = [a, b]_ρ`, no member of `Δ₂` has the weak class of `ρν_ρ^a`:
the avoidance hypothesis of `KPProductCalculus.segmentsCommute_of_peel`. -/
theorem KPCuspidalSegment.IsSeparatedFrom.avoid_start
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ₁.IsSeparatedFrom Δ₂) :
    ∀ l : Fin Δ₂.val.shape.length, Δ₂.memberWeakClass l ≠ Δ₁.memberWeakClass 0 := by
  intro l
  have hl : (l : ℕ) < Δ₂.val.length := l.isLt
  have h₁ := Δ₁.val.length_pos
  rw [KPCuspidalSegment.memberWeakClass_eq_weakClassAt,
    KPCuspidalSegment.memberWeakClass_eq_weakClassAt]
  exact h _ _ (by omega) (by omega) (by omega) (by omega)

/-- Separated cuspidal segments of the same rank commute, provided separated cuspidal segments of
length one and the same rank commute (`hbase`). The proof is an induction on length in the
manner of Lapid and Mínguez, Lemma A.7: the first member of a segment of length at least two is
peeled off by `KPProductCalculus.segmentsCommute_of_peel`. -/
theorem KPProductCalculus.segmentsCommute_of_areSeparated
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (hbase : ∀ Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε, Δ₁.val.length = 1 →
      Δ₂.val.length = 1 → Δ₂.val.rank = Δ₁.val.rank → Δ₁.AreSeparated Δ₂ →
      KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (hsep : Δ₁.AreSeparated Δ₂) : KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  suffices h : ∀ (m : ℕ) (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε),
      Δ₁.val.length + Δ₂.val.length = m → Δ₂.val.rank = Δ₁.val.rank → Δ₁.AreSeparated Δ₂ →
      KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ from h _ Δ₁ Δ₂ rfl hrank hsep
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Δ₁ Δ₂ hm hrank hsep
    have h₁pos := Δ₁.val.length_pos
    have h₂pos := Δ₂.val.length_pos
    by_cases h₁ : 1 < Δ₁.val.length
    · have hIl : (Δ₁.initial 1 Nat.one_pos).val.length = 1 := rfl
      have hTl : (Δ₁.terminal 1 h₁).val.length = Δ₁.val.length - 1 := rfl
      exact hcalc.segmentsCommute_of_peel hcrit hfac hrev hex Δ₁ Δ₂ h₁ hrank hsep.1.avoid_start
        (ih _ (by omega) _ _ rfl hrank (hsep.initial Nat.one_pos (by omega)))
        (ih _ (by omega) _ _ rfl hrank (hsep.terminal h₁))
    · by_cases h₂ : 1 < Δ₂.val.length
      · have hIl : (Δ₂.initial 1 Nat.one_pos).val.length = 1 := rfl
        have hTl : (Δ₂.terminal 1 h₂).val.length = Δ₂.val.length - 1 := rfl
        exact (hcalc.segmentsCommute_of_peel hcrit hfac hrev hex Δ₂ Δ₁ h₂ hrank.symm
          hsep.2.avoid_start
          (ih _ (by omega) _ _ rfl hrank.symm (hsep.symm.initial Nat.one_pos (by omega)))
          (ih _ (by omega) _ _ rfl hrank.symm (hsep.symm.terminal h₂))).symm
      · exact hbase Δ₁ Δ₂ (by omega) (by omega) hrank hsep

end Langlands.KazhdanPatterson
