import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Truncated

/-! # Verschiebung and coefficient maps on truncated Witt vectors -/

noncomputable section

namespace Langlands.TruncatedWitt

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

local notation "W" => WittVector p
local notation "Wₙ" => TruncatedWittVector p

private def verschiebungFun {n : ℕ} (x : Wₙ n R) : Wₙ (n + 1) R :=
  WittVector.truncate (n + 1) (WittVector.verschiebung x.out)

private theorem verschiebungFun_truncate (n : ℕ) (x : W R) :
    verschiebungFun (WittVector.truncate n x) = WittVector.truncate (n + 1) (WittVector.verschiebung x) := by
  apply TruncatedWittVector.ext
  intro i
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ i =>
    change (WittVector.truncate n x).out.coeff i = x.coeff i
    exact TruncatedWittVector.coeff_out (WittVector.truncate n x) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Insertion of a zero as the first Witt coordinate, raising the length by one. -/
def verschiebung (n : ℕ) : Wₙ n R →+ Wₙ (n + 1) R where
  toFun := verschiebungFun
  map_zero' := by
    rw [← (WittVector.truncate n).map_zero, verschiebungFun_truncate,
      (WittVector.verschiebung (p := p) (R := R)).map_zero, map_zero]
  map_add' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n R x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p n R y
    rw [← (WittVector.truncate n).map_add, verschiebungFun_truncate,
      verschiebungFun_truncate, verschiebungFun_truncate, map_add, map_add]

@[simp]
theorem verschiebung_truncate (n : ℕ) (x : W R) :
    verschiebung n (WittVector.truncate n x) = WittVector.truncate (n + 1) (WittVector.verschiebung x) :=
  verschiebungFun_truncate n x

@[simp]
theorem verschiebung_coeff_zero (n : ℕ) (x : Wₙ n R) :
    (verschiebung n x).coeff 0 = 0 :=
  rfl

@[simp]
theorem verschiebung_coeff_succ {n : ℕ} (x : Wₙ n R) (i : Fin n) :
    (verschiebung n x).coeff i.succ = x.coeff i :=
  TruncatedWittVector.coeff_out x i

theorem verschiebung_injective (n : ℕ) :
    Function.Injective (verschiebung (p := p) (R := R) n) := by
  intro x y h
  apply TruncatedWittVector.ext
  intro i
  simpa only [verschiebung_coeff_succ] using congrArg (fun z : Wₙ (n + 1) R => z.coeff i.succ) h

private def mapFun (n : ℕ) (f : R →+* S) (x : Wₙ n R) : Wₙ n S :=
  WittVector.truncate n (WittVector.map f x.out)

private theorem mapFun_truncate (n : ℕ) (f : R →+* S) (x : W R) :
    mapFun n f (WittVector.truncate n x) = WittVector.truncate n (WittVector.map f x) := by
  apply TruncatedWittVector.ext
  intro i
  change f ((WittVector.truncate n x).out.coeff i) = f (x.coeff i)
  rw [TruncatedWittVector.coeff_out, WittVector.coeff_truncate]

/-- Apply a coefficient ring homomorphism to a truncated Witt vector. -/
def map (n : ℕ) (f : R →+* S) : Wₙ n R →+* Wₙ n S where
  toFun := mapFun n f
  map_zero' := by
    rw [← (WittVector.truncate n).map_zero, mapFun_truncate, map_zero, map_zero]
  map_one' := by
    rw [← (WittVector.truncate n).map_one, mapFun_truncate, map_one, map_one]
  map_add' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n R x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p n R y
    rw [← (WittVector.truncate n).map_add, mapFun_truncate, mapFun_truncate, mapFun_truncate,
      map_add, map_add]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n R x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p n R y
    rw [← (WittVector.truncate n).map_mul, mapFun_truncate, mapFun_truncate, mapFun_truncate,
      map_mul, map_mul]

@[simp]
theorem map_coeff {n : ℕ} (f : R →+* S) (x : Wₙ n R) (i : Fin n) :
    (map n f x).coeff i = f (x.coeff i) := by
  change f (x.out.coeff i) = _
  rw [TruncatedWittVector.coeff_out]

@[simp]
theorem map_truncate (n : ℕ) (f : R →+* S) (x : W R) :
    map n f (WittVector.truncate n x) = WittVector.truncate n (WittVector.map f x) :=
  mapFun_truncate n f x

@[simp]
theorem map_verschiebung (n : ℕ) (f : R →+* S) (x : Wₙ n R) :
    map (n + 1) f (verschiebung n x) = verschiebung n (map n f x) := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n R x
  simp only [verschiebung_truncate, map_truncate, WittVector.map_verschiebung]

theorem verschiebung_mul_frobenius (n : ℕ) (x : Wₙ n R) (a : W R) :
    verschiebung n (x * WittVector.truncate n (WittVector.frobenius a)) =
      verschiebung n x * WittVector.truncate (n + 1) a := by
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [← (WittVector.truncate n).map_mul, verschiebung_truncate, WittVector.verschiebung_mul_frobenius,
    map_mul, verschiebung_truncate]

/-- Verschiebung within a fixed truncated length. The last coordinate
is discarded. -/
def verschiebungEnd (n : ℕ) : Wₙ n R →+ Wₙ n R :=
  (TruncatedWittVector.truncate (Nat.le_succ n)).toAddMonoidHom.comp (verschiebung n)

@[simp]
theorem verschiebungEnd_truncate (n : ℕ) (x : W R) :
    verschiebungEnd n (WittVector.truncate n x) = WittVector.truncate n (WittVector.verschiebung x) := by
  change TruncatedWittVector.truncate (Nat.le_succ n) (verschiebung n (WittVector.truncate n x)) = _
  rw [verschiebung_truncate, TruncatedWittVector.truncate_wittVector_truncate]

section CharP

variable [CharP R p]

/-- The Witt Frobenius on the truncated ring in characteristic `p`. -/
def frobenius (n : ℕ) : Wₙ n R →+* Wₙ n R :=
  map n (_root_.frobenius R p)

@[simp]
theorem frobenius_truncate (n : ℕ) (x : W R) :
    frobenius n (WittVector.truncate n x) = WittVector.truncate n (WittVector.frobenius x) := by
  rw [frobenius, map_truncate, WittVector.frobenius_eq_map_frobenius]

theorem frobenius_verschiebungEnd (n : ℕ) (x : Wₙ n R) :
    frobenius n (verschiebungEnd n x) = p • x := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [verschiebungEnd_truncate, frobenius_truncate, WittVector.frobenius_verschiebung, map_mul,
    map_natCast, nsmul_eq_mul, mul_comm]

theorem verschiebungEnd_frobenius (n : ℕ) (x : Wₙ n R) :
    verschiebungEnd n (frobenius n x) = p • x := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [frobenius_truncate, verschiebungEnd_truncate, WittVector.verschiebung_frobenius, map_mul,
    map_natCast, nsmul_eq_mul, mul_comm]

end CharP

end Langlands.TruncatedWitt
