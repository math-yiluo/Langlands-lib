import Langlands.Algebra.WittCovectorWindows
import Langlands.Algebra.EventuallyZeroWittOperators
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Witt covectors with a nilpotent tail -/

noncomputable section

open Filter

namespace Langlands.WittCovector

universe u v

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable {R : Type v} [CommRing R] [CharP R p] [Algebra k R]

local notation "W" => WittVector p

/-- A bound for the nilpotent tail of a covector sequence. -/
structure TailBound (R : Type v) [CommRing R] where
  ideal : Ideal R
  start : ℕ
  exponent : ℕ
  nilpotent : ideal ^ (exponent + 1) = ⊥

namespace TailBound

variable (B : TailBound R)

/-- All entries from the given index on belong to the nilpotent ideal. -/
def Contains (x : ℕ → R) : Prop :=
  ∀ i ≥ B.start, x i ∈ B.ideal

/-- Two nilpotent-tail bounds have a common bound given by the sum of
their ideals and the larger starting index. -/
def merge (C : TailBound R) : TailBound R where
  ideal := B.ideal ⊔ C.ideal
  start := max B.start C.start
  exponent := B.exponent + C.exponent + 1
  nilpotent := by
    rw [show B.exponent + C.exponent + 1 + 1 = (B.exponent + 1) + (C.exponent + 1) by omega]
    apply le_antisymm ?_ bot_le
    have h := Ideal.sup_pow_add_le_pow_sup_pow
      (I := B.ideal) (J := C.ideal) (n := B.exponent + 1) (m := C.exponent + 1)
    rw [B.nilpotent, C.nilpotent, sup_idem] at h
    exact h

theorem merge_contains_left {C : TailBound R} {x : ℕ → R} (h : B.Contains x) :
    (B.merge C).Contains x := by
  intro i hi
  exact (le_sup_left : B.ideal ≤ B.ideal ⊔ C.ideal) (h i ((le_max_left _ _).trans hi))

theorem merge_contains_right {C : TailBound R} {x : ℕ → R} (h : C.Contains x) :
    (B.merge C).Contains x := by
  intro i hi
  exact (le_sup_right : C.ideal ≤ B.ideal ⊔ C.ideal) (h i ((le_max_right _ _).trans hi))

end TailBound

/-- Full Witt covectors are sequences with a left tail in a nilpotent ideal. -/
def Full (_p : ℕ) (R : Type v) [CommRing R] : Type v :=
  {x : ℕ → R // ∃ B : TailBound R, B.Contains x}

namespace Full

/-- The entry at index `i` is labelled `-i` in covector notation. -/
def coeff (x : Full p R) (i : ℕ) : R := x.1 i

omit [Fact p.Prime] [CharP R p] in
@[ext]
theorem ext {x y : Full p R} (h : ∀ i, x.coeff i = y.coeff i) : x = y :=
  Subtype.ext (funext h)

omit [Fact p.Prime] [CharP R p] in
theorem exists_tailBound (x : Full p R) : ∃ B : TailBound R, B.Contains x.coeff :=
  x.property

omit [Fact p.Prime] [CharP R p] in
theorem exists_common_tailBound (x y : Full p R) :
    ∃ B : TailBound R, B.Contains x.coeff ∧ B.Contains y.coeff := by
  obtain ⟨B, hx⟩ := x.exists_tailBound
  obtain ⟨C, hy⟩ := y.exists_tailBound
  exact ⟨B.merge C, B.merge_contains_left hx, B.merge_contains_right hy⟩

instance : Zero (Full p R) :=
  ⟨⟨fun _ => 0, ⟨⟨⊥, 0, 0, by simp⟩, fun _ _ => Ideal.zero_mem _⟩⟩⟩

omit [Fact p.Prime] [CharP R p] in
@[simp]
theorem coeff_zero (i : ℕ) : coeff (0 : Full p R) i = 0 := rfl

/-- A finite window is an eventually zero covector by padding its left tail. -/
def cutoff (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
    [CharP R p] [Algebra k R] (x : Full p R) (n : ℕ) : EventuallyZero p k R :=
  ofStage p k R n (WittVector.truncate (n + 1) (window p n x.coeff))

theorem cutoff_coeff (x : Full p R) (n i : ℕ) :
    WittCovector.coeff p k R (x.cutoff p k n) i = if i ≤ n then x.coeff i else 0 := by
  let z : Stage p k R n := WittVector.truncate (n + 1) (window p n x.coeff)
  change WittCovector.coeff p k R (ofStage p k R n z) i = _
  rw [coeff_ofStage]
  by_cases h : i ≤ n
  · rw [dite_eq_left h, ite_eq_left h]
    change (window p n x.coeff).coeff (n - i) = x.coeff i
    rw [window_coeff, ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self h]
  · rw [dite_eq_right h, ite_eq_right h]

private def residuePrefix (I : Ideal R) (n i : ℕ) : W R →+* TruncatedWittVector p (n - i + 1) (R ⧸ I) :=
  (WittVector.truncate (n - i + 1)).comp (WittVector.map (Ideal.Quotient.mk I))

omit [CharP R p] in
private theorem residuePrefix_window_eq_zero {B : TailBound R} {x : ℕ → R} (hx : B.Contains x)
    {n i : ℕ} (hi : B.start ≤ i) (hin : i ≤ n) :
    residuePrefix (p := p) B.ideal n i (window p n x) = 0 := by
  apply TruncatedWittVector.ext
  intro j
  have hj : j.val ≤ n - i := Nat.le_of_lt_succ j.isLt
  change (Ideal.Quotient.mk B.ideal) ((window p n x).coeff j.val) =
    (0 : TruncatedWittVector p (n - i + 1) (R ⧸ B.ideal)).coeff j
  rw [TruncatedWittVector.coeff_zero, Ideal.Quotient.eq_zero_iff_mem, window_coeff,
    ite_eq_left (show j.val ≤ n by omega)]
  exact hx _ (by omega)

omit [CharP R p] in
private theorem coeff_mem_of_residuePrefix_zero {I : Ideal R} {n i : ℕ} {z : W R}
    (hz : residuePrefix I n i z = 0) : z.coeff (n - i) ∈ I := by
  have h := congrArg (TruncatedWittVector.coeff ⟨n - i, Nat.lt_succ_self _⟩) hz
  change (Ideal.Quotient.mk I) (z.coeff (n - i)) =
    (0 : TruncatedWittVector p (n - i + 1) (R ⧸ I)).coeff ⟨n - i, Nat.lt_succ_self _⟩ at h
  rw [TruncatedWittVector.coeff_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

omit [CharP R p] in
private theorem addWindow_mem {B : TailBound R} {x y : ℕ → R}
    (hx : B.Contains x) (hy : B.Contains y) {n i : ℕ} (hi : B.start ≤ i) (hin : i ≤ n) :
    addWindow p x y n i ∈ B.ideal := by
  apply coeff_mem_of_residuePrefix_zero (n := n) (i := i)
  rw [map_add, residuePrefix_window_eq_zero hx hi hin, residuePrefix_window_eq_zero hy hi hin, add_zero]

omit [CharP R p] in
private theorem negWindow_mem {B : TailBound R} {x : ℕ → R}
    (hx : B.Contains x) {n i : ℕ} (hi : B.start ≤ i) (hin : i ≤ n) :
    negWindow p x n i ∈ B.ideal := by
  apply coeff_mem_of_residuePrefix_zero (n := n) (i := i)
  rw [map_neg, residuePrefix_window_eq_zero hx hi hin, neg_zero]

omit [CharP R p] in
private theorem smulWindow_mem (a : W k) {B : TailBound R} {x : ℕ → R}
    (hx : B.Contains x) {n i : ℕ} (hi : B.start ≤ i) (hin : i ≤ n) :
    smulWindow k a x n i ∈ B.ideal := by
  unfold smulWindow
  apply coeff_mem_of_residuePrefix_zero (n := n) (i := i)
  rw [map_mul, residuePrefix_window_eq_zero hx hi hin, zero_mul]

omit [CharP R p] in
private theorem addWindow_stabilizes (x y : Full p R) (i : ℕ) :
    ∃ z, ∀ᶠ n in atTop, addWindow p x.coeff y.coeff n i = z := by
  obtain ⟨B, hx, hy⟩ := exists_common_tailBound x y
  refine ⟨addWindow p x.coeff y.coeff (max B.start i + B.exponent) i,
    eventually_atTop.mpr ⟨max B.start i + B.exponent, ?_⟩⟩
  intro n hn
  exact addWindow_stable B.nilpotent hn hx hy

omit [CharP R p] in
private theorem negWindow_stabilizes (x : Full p R) (i : ℕ) :
    ∃ z, ∀ᶠ n in atTop, negWindow p x.coeff n i = z := by
  obtain ⟨B, hx⟩ := x.exists_tailBound
  refine ⟨negWindow p x.coeff (max B.start i + B.exponent) i,
    eventually_atTop.mpr ⟨max B.start i + B.exponent, ?_⟩⟩
  intro n hn
  exact negWindow_stable B.nilpotent hn hx

private theorem smulWindow_stabilizes (a : W k) (x : Full p R) (i : ℕ) :
    ∃ z, ∀ᶠ n in atTop, smulWindow k a x.coeff n i = z := by
  obtain ⟨B, hx⟩ := x.exists_tailBound
  refine ⟨smulWindow k a x.coeff (max B.start i + B.exponent) i,
    eventually_atTop.mpr ⟨max B.start i + B.exponent, ?_⟩⟩
  intro n hn
  exact smulWindow_stable k B.nilpotent hn a hx

private theorem stableMem {I : Ideal R} {a : R} {g : ℕ → R}
    (h : ∀ᶠ n in atTop, g n = a) (hm : ∀ᶠ n in atTop, g n ∈ I) : a ∈ I := by
  obtain ⟨n, he, hmem⟩ := (h.and hm).exists
  exact he ▸ hmem

/-- Addition takes the stable coefficient of each sufficiently long sum window. -/
def add (p : ℕ) [Fact p.Prime] (x y : Full p R) : Full p R := by
  classical
  let z i := (addWindow_stabilizes (p := p) x y i).choose
  refine ⟨z, ?_⟩
  obtain ⟨B, hx, hy⟩ := exists_common_tailBound x y
  refine ⟨B, fun i hi => ?_⟩
  exact stableMem (addWindow_stabilizes (p := p) x y i).choose_spec
    (eventually_atTop.mpr ⟨i, fun _ hn => addWindow_mem (p := p) hx hy hi hn⟩)

/-- Negation takes the stable coefficient of each negated window. -/
def neg (p : ℕ) [Fact p.Prime] (x : Full p R) : Full p R := by
  classical
  let z i := (negWindow_stabilizes (p := p) x i).choose
  refine ⟨z, ?_⟩
  obtain ⟨B, hx⟩ := x.exists_tailBound
  refine ⟨B, fun i hi => ?_⟩
  exact stableMem (negWindow_stabilizes (p := p) x i).choose_spec
    (eventually_atTop.mpr ⟨i, fun _ hn => negWindow_mem (p := p) hx hi hn⟩)

/-- Witt scalar multiplication takes the stable coefficients with the
inverse Frobenius twist on the scalar at each finite length. -/
def smul (a : W k) (x : Full p R) : Full p R := by
  classical
  let z i := (smulWindow_stabilizes a x i).choose
  refine ⟨z, ?_⟩
  obtain ⟨B, hx⟩ := x.exists_tailBound
  refine ⟨B, fun i hi => ?_⟩
  exact stableMem (smulWindow_stabilizes a x i).choose_spec
    (eventually_atTop.mpr ⟨i, fun _ hn => smulWindow_mem a hx hi hn⟩)

omit [CharP R p] in
theorem eventually_addWindow (x y : Full p R) (i : ℕ) :
    ∀ᶠ n in atTop, addWindow p x.coeff y.coeff n i = (x.add p y).coeff i :=
  (addWindow_stabilizes x y i).choose_spec

omit [CharP R p] in
theorem eventually_negWindow (x : Full p R) (i : ℕ) :
    ∀ᶠ n in atTop, negWindow p x.coeff n i = (x.neg p).coeff i :=
  (negWindow_stabilizes x i).choose_spec

theorem eventually_smulWindow (a : W k) (x : Full p R) (i : ℕ) :
    ∀ᶠ n in atTop, smulWindow k a x.coeff n i = (smul a x).coeff i :=
  (smulWindow_stabilizes a x i).choose_spec

omit [CharP R p] in
theorem add_contains {B : TailBound R} {x y : Full p R}
    (hx : B.Contains x.coeff) (hy : B.Contains y.coeff) : B.Contains (x.add p y).coeff :=
  fun i hi => stableMem (eventually_addWindow x y i)
    (eventually_atTop.mpr ⟨i, fun _ hn => addWindow_mem hx hy hi hn⟩)

omit [CharP R p] in
theorem neg_contains {B : TailBound R} {x : Full p R}
    (hx : B.Contains x.coeff) : B.Contains (x.neg p).coeff :=
  fun i hi => stableMem (eventually_negWindow x i)
    (eventually_atTop.mpr ⟨i, fun _ hn => negWindow_mem hx hi hn⟩)

theorem smul_contains {B : TailBound R} {x : Full p R} (a : W k)
    (hx : B.Contains x.coeff) : B.Contains (smul a x).coeff :=
  fun i hi => stableMem (eventually_smulWindow a x i)
    (eventually_atTop.mpr ⟨i, fun _ hn => smulWindow_mem a hx hi hn⟩)

end Full

end Langlands.WittCovector
