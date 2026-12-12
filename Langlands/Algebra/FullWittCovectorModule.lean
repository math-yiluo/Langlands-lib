import Langlands.Algebra.FullWittCovector
import Mathlib.Order.Filter.Finite

/-! # The Witt module structure on full covectors -/

noncomputable section

open Filter

namespace Langlands.WittCovector.Full

universe u v

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable {R : Type v} [CommRing R] [CharP R p] [Algebra k R]

local notation "W" => WittVector p
local notation "FiniteCovectors" => EventuallyZero p k R
local notation "Covectors" => Full p R
local notation "entry" => WittCovector.coeff p k R

/-- Regard an eventually zero covector as a covector with nilpotent tail
by using the zero ideal on the zero tail. -/
def ofEventuallyZero (z : FiniteCovectors) : Covectors := by
  refine ⟨entry z, ?_⟩
  obtain ⟨n, hn⟩ := WittCovector.coeff_eventuallyZero p k R z
  exact ⟨⟨⊥, n + 1, 0, by simp⟩, fun i hi => Ideal.mem_bot.mpr (hn i hi)⟩

@[simp]
theorem ofEventuallyZero_coeff (z : FiniteCovectors) (i : ℕ) :
    (ofEventuallyZero z).coeff i = entry z i := rfl

private theorem eventually_cutoff_ofEventuallyZero (z : FiniteCovectors) :
    ∀ᶠ n in atTop, (ofEventuallyZero z).cutoff p k n = z := by
  obtain ⟨N, hN⟩ := WittCovector.coeff_eventuallyZero p k R z
  apply (eventually_ge_atTop N).mono
  intro n hn
  apply WittCovector.ext p k R
  intro i
  rw [cutoff_coeff]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, ofEventuallyZero_coeff]
  · rw [ite_eq_right hi, hN i (hn.trans_lt (lt_of_not_ge hi))]

private theorem cutoff_congr (x y : Covectors) (n : ℕ) (h : ∀ i ≤ n, x.coeff i = y.coeff i) :
    x.cutoff p k n = y.cutoff p k n := by
  apply WittCovector.ext p k R
  intro i
  rw [cutoff_coeff, cutoff_coeff]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, ite_eq_left hi, h i hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

private theorem coeff_cutoff_add (x y : Covectors) (n i : ℕ) (hi : i ≤ n) :
    entry (x.cutoff p k n + y.cutoff p k n) i = addWindow p x.coeff y.coeff n i := by
  let tx : Stage p k R n := WittVector.truncate (n + 1) (window p n x.coeff)
  let ty : Stage p k R n := WittVector.truncate (n + 1) (window p n y.coeff)
  change entry (ofStage p k R n tx + ofStage p k R n ty) i = _
  rw [← map_add, coeff_ofStage, dite_eq_left hi]
  change ((WittVector.truncate (n + 1) (window p n x.coeff) +
    WittVector.truncate (n + 1) (window p n y.coeff)).coeff ⟨n - i, by omega⟩) = _
  rw [← map_add, WittVector.coeff_truncate]
  rfl

private theorem coeff_cutoff_neg (x : Covectors) (n i : ℕ) (hi : i ≤ n) :
    entry (-x.cutoff p k n) i = negWindow p x.coeff n i := by
  let tx : Stage p k R n := WittVector.truncate (n + 1) (window p n x.coeff)
  change entry (-ofStage p k R n tx) i = _
  rw [← map_neg, coeff_ofStage, dite_eq_left hi]
  change (-(WittVector.truncate (n + 1) (window p n x.coeff))).coeff ⟨n - i, by omega⟩ = _
  rw [← map_neg, WittVector.coeff_truncate]
  rfl

private theorem coeff_cutoff_smul (a : W k) (x : Covectors) (n i : ℕ) (hi : i ≤ n) :
    entry (a • x.cutoff p k n) i = smulWindow k a x.coeff n i := by
  let tx : Stage p k R n := WittVector.truncate (n + 1) (window p n x.coeff)
  change entry (a • ofStage p k R n tx) i = _
  rw [← map_smul, coeff_ofStage, dite_eq_left hi]
  let b : W R := WittVector.map (algebraMap k R) (inverseFrobeniusIter p k n a)
  change (WittVector.truncate (n + 1) b *
    WittVector.truncate (n + 1) (window p n x.coeff)).coeff ⟨n - i, by omega⟩ = _
  rw [← map_mul, WittVector.coeff_truncate, mul_comm]
  rfl

private theorem coeff_cutoff_add_stable {B : TailBound R} {x y : Covectors}
    (hx : B.Contains x.coeff) (hy : B.Contains y.coeff) {i : ℕ} :
    entry (x.cutoff p k (max B.start i + B.exponent) +
      y.cutoff p k (max B.start i + B.exponent)) i = (x.add p y).coeff i := by
  rw [coeff_cutoff_add _ _ _ _ (by have := le_max_right B.start i; omega)]
  obtain ⟨n, hn, he⟩ :=
    ((eventually_ge_atTop (max B.start i + B.exponent)).and (eventually_addWindow x y i)).exists
  exact (addWindow_stable B.nilpotent hn hx hy).symm.trans he

private theorem coeff_cutoff_neg_stable {B : TailBound R} {x : Covectors}
    (hx : B.Contains x.coeff) {i : ℕ} :
    entry (-x.cutoff p k (max B.start i + B.exponent)) i = (x.neg p).coeff i := by
  rw [coeff_cutoff_neg _ _ _ (by have := le_max_right B.start i; omega)]
  obtain ⟨n, hn, he⟩ :=
    ((eventually_ge_atTop (max B.start i + B.exponent)).and (eventually_negWindow x i)).exists
  exact (negWindow_stable B.nilpotent hn hx).symm.trans he

private theorem coeff_cutoff_smul_stable {B : TailBound R} {x : Covectors}
    (hx : B.Contains x.coeff) (a : W k) {i : ℕ} :
    entry (a • x.cutoff p k (max B.start i + B.exponent)) i = (smul a x).coeff i := by
  rw [coeff_cutoff_smul _ _ _ _ (by have := le_max_right B.start i; omega)]
  obtain ⟨n, hn, he⟩ :=
    ((eventually_ge_atTop (max B.start i + B.exponent)).and (eventually_smulWindow a x i)).exists
  exact (smulWindow_stable k B.nilpotent hn a hx).symm.trans he

theorem ofEventuallyZero_add (z w : FiniteCovectors) :
    ofEventuallyZero (z + w) = (ofEventuallyZero z).add p (ofEventuallyZero w) := by
  apply Full.ext
  intro i
  have h := (eventually_cutoff_ofEventuallyZero z).and (eventually_cutoff_ofEventuallyZero w)
  obtain ⟨n, ⟨hz, hw⟩, hi, he⟩ :=
    (h.and ((eventually_ge_atTop i).and (eventually_addWindow (ofEventuallyZero z) (ofEventuallyZero w) i))).exists
  rw [← coeff_cutoff_add (k := k) _ _ _ _ hi, hz, hw] at he
  exact he

theorem ofEventuallyZero_neg (z : FiniteCovectors) :
    ofEventuallyZero (-z) = (ofEventuallyZero z).neg p := by
  apply Full.ext
  intro i
  obtain ⟨n, hz, hi, he⟩ :=
    ((eventually_cutoff_ofEventuallyZero z).and
      ((eventually_ge_atTop i).and (eventually_negWindow (ofEventuallyZero z) i))).exists
  rw [← coeff_cutoff_neg (k := k) _ _ _ hi, hz] at he
  exact he

theorem ofEventuallyZero_smul (a : W k) (z : FiniteCovectors) :
    ofEventuallyZero (a • z) = smul a (ofEventuallyZero z) := by
  apply Full.ext
  intro i
  obtain ⟨n, hz, hi, he⟩ :=
    ((eventually_cutoff_ofEventuallyZero z).and
      ((eventually_ge_atTop i).and (eventually_smulWindow a (ofEventuallyZero z) i))).exists
  rw [← coeff_cutoff_smul _ _ _ _ hi, hz] at he
  exact he

/-- Finite covectors approximate a full covector if each coordinate stabilizes
and all the covectors share a nilpotent tail bound. -/
structure Approximates (B : TailBound R) (s : ℕ → FiniteCovectors) (x : Covectors) : Prop where
  tail : B.Contains x.coeff
  tails : ∀ n, B.Contains (entry (s n))
  eventually_eq : ∀ i, ∀ᶠ n in atTop, entry (s n) i = x.coeff i

theorem Approximates.unique {B : TailBound R} {s : ℕ → FiniteCovectors} {x y : Covectors}
    (hx : Approximates B s x) (hy : Approximates B s y) : x = y := by
  apply Full.ext
  intro i
  obtain ⟨_, he, hf⟩ := ((hx.eventually_eq i).and (hy.eventually_eq i)).exists
  exact he.symm.trans hf

theorem Approximates.cutoffs {B : TailBound R} {x : Covectors} (hx : B.Contains x.coeff) :
    Approximates B (x.cutoff p k) x where
  tail := hx
  tails n i hi := by
    rw [cutoff_coeff]
    split
    · exact hx i hi
    · exact B.ideal.zero_mem
  eventually_eq i := (eventually_ge_atTop i).mono fun n hn => by rw [cutoff_coeff, ite_eq_left hn]

theorem Approximates.zero (B : TailBound R) :
    Approximates B (fun _ => (0 : FiniteCovectors)) 0 := by
  have h (i : ℕ) : entry (0 : FiniteCovectors) i = 0 := by
    rw [← (ofStage p k R 0).map_zero, coeff_ofStage]
    split
    · exact TruncatedWittVector.coeff_zero p 1 R _
    · rfl
  refine ⟨fun _ _ => B.ideal.zero_mem, fun _ i _ => ?_, fun i => Filter.Eventually.of_forall fun _ => h i⟩
  rw [h]
  exact B.ideal.zero_mem

private theorem Approximates.eventually_cutoff_eq {B : TailBound R} {s : ℕ → FiniteCovectors}
    {x : Covectors} (h : Approximates B s x) (N : ℕ) :
    ∀ᶠ n in atTop, (ofEventuallyZero (s n)).cutoff p k N = x.cutoff p k N := by
  have he : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (N + 1), entry (s n) j = x.coeff j :=
    (eventually_all_finset _).mpr fun j _ => h.eventually_eq j
  exact he.mono fun _ hn => cutoff_congr _ _ _ fun j hj => hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem Approximates.add {B : TailBound R} {s t : ℕ → FiniteCovectors} {x y : Covectors}
    (hx : Approximates B s x) (hy : Approximates B t y) :
    Approximates B (fun n => s n + t n) (x.add p y) where
  tail := add_contains hx.tail hy.tail
  tails n := by
    change B.Contains (ofEventuallyZero (s n + t n)).coeff
    rw [ofEventuallyZero_add]
    exact add_contains (hx.tails n) (hy.tails n)
  eventually_eq i := by
    let c := max B.start i + B.exponent
    filter_upwards [hx.eventually_cutoff_eq c, hy.eventually_cutoff_eq c] with n hn hm
    change (ofEventuallyZero (s n + t n)).coeff i = _
    rw [ofEventuallyZero_add, ← coeff_cutoff_add_stable (k := k) (hx.tails n) (hy.tails n), hn, hm]
    exact coeff_cutoff_add_stable hx.tail hy.tail

theorem Approximates.neg {B : TailBound R} {s : ℕ → FiniteCovectors} {x : Covectors}
    (hx : Approximates B s x) : Approximates B (fun n => -s n) (x.neg p) where
  tail := neg_contains hx.tail
  tails n := by
    change B.Contains (ofEventuallyZero (-s n)).coeff
    rw [ofEventuallyZero_neg]
    exact neg_contains (hx.tails n)
  eventually_eq i := by
    let c := max B.start i + B.exponent
    filter_upwards [hx.eventually_cutoff_eq c] with n hn
    change (ofEventuallyZero (-s n)).coeff i = _
    rw [ofEventuallyZero_neg, ← coeff_cutoff_neg_stable (k := k) (hx.tails n), hn]
    exact coeff_cutoff_neg_stable hx.tail

theorem Approximates.smul {B : TailBound R} {s : ℕ → FiniteCovectors} {x : Covectors}
    (hx : Approximates B s x) (a : W k) : Approximates B (fun n => a • s n) (smul a x) where
  tail := smul_contains a hx.tail
  tails n := by
    change B.Contains (ofEventuallyZero (a • s n)).coeff
    rw [ofEventuallyZero_smul]
    exact smul_contains a (hx.tails n)
  eventually_eq i := by
    let c := max B.start i + B.exponent
    filter_upwards [hx.eventually_cutoff_eq c] with n hn
    change (ofEventuallyZero (a • s n)).coeff i = _
    rw [ofEventuallyZero_smul, ← coeff_cutoff_smul_stable (hx.tails n) a, hn]
    exact coeff_cutoff_smul_stable hx.tail a

section AddCommGroup

private local instance : Add Covectors := ⟨add p⟩
private local instance : Neg Covectors := ⟨neg p⟩

private abbrev addCommGroupOfPerfectBase (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
    [Algebra k R] : AddCommGroup Covectors where
  add := add p
  neg := neg p
  add_assoc x y z := by
    change (x.add p y).add p z = x.add p (y.add p z)
    obtain ⟨B, hx, hy⟩ := exists_common_tailBound x y
    obtain ⟨C, hz⟩ := z.exists_tailBound
    have hX := Approximates.cutoffs (k := k) (B.merge_contains_left (C := C) hx)
    have hY := Approximates.cutoffs (k := k) (B.merge_contains_left (C := C) hy)
    have hZ := Approximates.cutoffs (k := k) (B.merge_contains_right hz)
    exact ((hX.add hY).add hZ).unique (by simpa only [add_assoc] using hX.add (hY.add hZ))
  zero_add x := by
    obtain ⟨B, hx⟩ := x.exists_tailBound
    have hX := Approximates.cutoffs (k := k) hx
    exact ((Approximates.zero B).add hX).unique (by simpa only [zero_add] using hX)
  add_zero x := by
    obtain ⟨B, hx⟩ := x.exists_tailBound
    have hX := Approximates.cutoffs (k := k) hx
    exact (hX.add (Approximates.zero B)).unique (by simpa only [add_zero] using hX)
  add_comm x y := by
    change x.add p y = y.add p x
    obtain ⟨B, hx, hy⟩ := exists_common_tailBound x y
    have hX := Approximates.cutoffs (k := k) hx
    have hY := Approximates.cutoffs (k := k) hy
    exact (hX.add hY).unique (by simpa only [add_comm] using hY.add hX)
  neg_add_cancel x := by
    obtain ⟨B, hx⟩ := x.exists_tailBound
    have hX := Approximates.cutoffs (k := k) hx
    exact (hX.neg.add hX).unique (by simpa only [neg_add_cancel] using Approximates.zero (k := k) B)
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

end AddCommGroup

/-- The stable Witt operations make full covectors an additive group. -/
instance : AddCommGroup Covectors :=
  letI : Algebra (ZMod p) R := ZMod.algebra R p
  addCommGroupOfPerfectBase (ZMod p)

theorem add_def (x y : Covectors) : x + y = x.add p y := rfl

theorem neg_def (x : Covectors) : -x = x.neg p := rfl

/-- Full covectors are a module over Witt vectors of the perfect base. -/
instance : Module (W k) Covectors where
  smul := smul
  one_smul x := by
    obtain ⟨B, hx⟩ := x.exists_tailBound
    have h := Approximates.cutoffs (k := k) hx
    exact (h.smul (1 : W k)).unique (by simpa only [one_smul] using h)
  mul_smul a b x := by
    change smul (a * b) x = smul a (smul b x)
    obtain ⟨B, hx⟩ := x.exists_tailBound
    have h := Approximates.cutoffs (k := k) hx
    exact (h.smul (a * b)).unique (by simpa only [mul_smul] using (h.smul b).smul a)
  smul_add a x y := by
    change smul a (x.add p y) = (smul a x).add p (smul a y)
    obtain ⟨B, hx, hy⟩ := exists_common_tailBound x y
    have hX := Approximates.cutoffs (k := k) hx
    have hY := Approximates.cutoffs (k := k) hy
    exact ((hX.add hY).smul a).unique (by simpa only [smul_add] using (hX.smul a).add (hY.smul a))
  smul_zero a := by
    let B : TailBound R := ⟨⊥, 0, 0, by simp⟩
    exact ((Approximates.zero B).smul a).unique (by simpa only [smul_zero] using Approximates.zero (k := k) B)
  add_smul a b x := by
    change smul (a + b) x = (smul a x).add p (smul b x)
    obtain ⟨B, hx⟩ := x.exists_tailBound
    have h := Approximates.cutoffs (k := k) hx
    exact (h.smul (a + b)).unique (by simpa only [add_smul] using (h.smul a).add (h.smul b))
  zero_smul x := by
    obtain ⟨B, hx⟩ := x.exists_tailBound
    have h := Approximates.cutoffs (k := k) hx
    exact (h.smul (0 : W k)).unique (by simpa only [zero_smul] using Approximates.zero (k := k) B)

theorem smul_def (a : W k) (x : Covectors) : a • x = smul a x := rfl

/-- The inclusion of eventually zero covectors into the full Witt module. -/
def ofEventuallyZeroLinear : FiniteCovectors →ₗ[W k] Covectors where
  toFun := ofEventuallyZero
  map_add' := ofEventuallyZero_add
  map_smul' := ofEventuallyZero_smul

@[simp]
theorem ofEventuallyZeroLinear_coeff (z : FiniteCovectors) (i : ℕ) :
    (ofEventuallyZeroLinear z).coeff i = entry z i := rfl

theorem ofEventuallyZeroLinear_injective :
    Function.Injective (ofEventuallyZeroLinear (p := p) (k := k) (R := R)) := by
  intro x y he
  apply WittCovector.ext p k R
  intro i
  exact congrArg (fun z : Covectors => z.coeff i) he

end Langlands.WittCovector.Full
