import Langlands.Algebra.ArtinHasseInverse
import Langlands.Algebra.FullWittCovectorOperators

/-! # Verschiebung-fixed Witt covectors and principal units -/

noncomputable section

namespace Langlands.ArtinHasse

open WittCovector Filter

universe u v

variable {p : ℕ} [Fact p.Prime] {R S : Type v} [CommRing R] [CommRing S]
  (a : ℤ_[p] →+* R)

/-- The constant covector with Artin–Hasse value `u`. -/
def unitCovector (u : R) (hu : IsNilpotent (u-1)) : Full p R := by
  let x := inverseValue a u hu
  let n := nilpotencyClass x
  have hn := pow_nilpotencyClass (inverseValue_nil a hu)
  have hI : Ideal.span {x} ^ (n+1) = (⊥ : Ideal R) := by
    rw [Ideal.span_singleton_pow, pow_succ, show x ^ n = 0 from hn, zero_mul,
      Ideal.span_singleton_eq_bot]
  exact ⟨fun _ => x, ⟨⟨Ideal.span {x}, 0, n, hI⟩, fun _ _ => Ideal.subset_span (by simp)⟩⟩

@[simp] theorem unitCovector_coeff {u : R} (hu : IsNilpotent (u-1)) (i : ℕ) :
    (unitCovector a u hu).coeff i = inverseValue a u hu := rfl

variable [CharP R p] [CharP S p] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  [Algebra k R] [Algebra k S]

local notation "V" => Full.verschiebung (k := k)

@[simp] theorem unitCovector_fixed {u : R} (hu : IsNilpotent (u-1)) :
    V (unitCovector a u hu) = unitCovector a u hu := by ext; rfl

variable {x y : Full p R}

theorem coeff_of_fixed (hx : V x = x) (i : ℕ) : x.coeff i = x.coeff 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact (congrArg (fun z : Full p R => z.coeff i) hx).trans ih

theorem nil_of_fixed (hx : V x = x) : IsNilpotent (x.coeff 0) := by
  obtain ⟨B,hB⟩ := x.exists_tailBound
  refine ⟨B.exponent+1, ?_⟩
  have he := Ideal.pow_mem_pow (hB B.start le_rfl) (B.exponent+1)
  rw [B.nilpotent, Ideal.mem_bot, coeff_of_fixed hx] at he
  exact he

theorem fixed_ext (hx : V x = x) (hy : V y = y)
    (he : value a (x.coeff 0) = value a (y.coeff 0)) : x = y := by
  ext i
  rw [coeff_of_fixed hx, coeff_of_fixed hy]
  exact value_inj a (nil_of_fixed hx) (nil_of_fixed hy) he

private theorem window_fixed (hx : V x = x) (n : ℕ) :
    window p n x.coeff = WittVector.init (n+1) (repeated p (x.coeff 0)) := by
  ext j
  simp [window, WittVector.init, WittVector.select, coeff_of_fixed hx]

private theorem addWindow_fixed (hx : V x = x) (hy : V y = y) (n : ℕ) :
    addWindow p x.coeff y.coeff n 0 = (repeated p (x.coeff 0) + repeated p (y.coeff 0)).coeff n := by
  rw [addWindow, window_fixed hx, window_fixed hy, Nat.sub_zero]
  have he := congrArg (fun z : WittVector p R => z.coeff n)
    (WittVector.init_add (repeated p (x.coeff 0)) (repeated p (y.coeff 0)) (n+1))
  simpa only [WittVector.init, WittVector.select, WittVector.coeff_mk,
    ite_eq_left (Nat.lt_succ_self n)] using he.symm

/-- Artin–Hasse evaluation converts addition on fixed covectors to multiplication. -/
theorem value_fixed_add (hx : V x = x) (hy : V y = y) :
    value a ((x+y).coeff 0) = value a (x.coeff 0) * value a (y.coeff 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Full.eventually_addWindow x y 0)
  have he (i : ℕ) (hi : N ≤ i) :
      (repeated p (x.coeff 0) + repeated p (y.coeff 0)).coeff i = (x+y).coeff 0 :=
    (addWindow_fixed hx hy i).symm.trans (hN i hi)
  rw [← he N le_rfl]
  apply value_repeated_add a (nil_of_fixed hx) (nil_of_fixed hy)
  intro i hi
  exact (he _ (by omega)).trans (he i hi).symm

theorem unitCovector_mul {u v : R} (hu : IsNilpotent (u-1)) (hv : IsNilpotent (v-1))
    (huv : IsNilpotent (u*v-1)) :
    unitCovector a (u*v) huv = unitCovector a u hu + unitCovector a v hv := by
  let : Algebra (ZMod p) R := ZMod.algebra R p
  have hx := unitCovector_fixed (k := ZMod p) a hu
  have hy := unitCovector_fixed (k := ZMod p) a hv
  apply fixed_ext a (unitCovector_fixed (k := ZMod p) a huv) (by rw [map_add, hx, hy])
  rw [value_fixed_add a hx hy]
  simp

theorem map_unitCovector (f : R →ₐ[k] S) {u : R} (hu : IsNilpotent (u-1))
    (hv : IsNilpotent (f u-1)) :
    Full.map f (unitCovector a u hu) = unitCovector (f.toRingHom.comp a) (f u) hv := by
  ext i
  exact map_inverseValue a hu f.toRingHom hv

end Langlands.ArtinHasse
