import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! # Excluding large prime periods by reduction on a cyclic lattice -/

namespace Langlands

open Module Finset

/-- A bound for prime periods on torsion-free modules of rank at most `d` over
an integral principal ideal ring admitting a map to a finite field `k`. -/
noncomputable def largePrimePeriodBound (k : Type*) [Field k] (d : ℕ) : ℕ :=
  max (ringChar k) (Nat.card k ^ (d * d))

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] [Finite k]
  {p d : ℕ} [hp : Fact p.Prime]

private theorem geom_sum_ne_zero_of_large_prime
    (f : R →+* k) (h : largePrimePeriodBound k d < p)
    {L : Type*} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Free R L]
    [Nontrivial L] (hd : finrank R L ≤ d) (C : Module.End R L) :
    ∑ i ∈ range p, C ^ i ≠ 0 := by
  intro hC
  obtain ⟨hchar, hsize⟩ := max_lt_iff.mp h
  have hpow : C ^ p = 1 := sub_eq_zero.mp (by rw [← geom_sum_mul, hC, zero_mul])
  let ρ : Module.End R L →+* Matrix (Fin (finrank R L)) (Fin (finrank R L)) k :=
    f.mapMatrix.comp (LinearMap.toMatrixAlgEquiv (finBasis R L)).toRingHom
  have hρ : ρ C = 1 := by
    by_contra hn
    have ho := orderOf_eq_prime (show (ρ C) ^ p = 1 by rw [← map_pow, hpow, map_one]) hn
    have hl := orderOf_le_card (x := ρ C)
    rw [ho, Matrix.card_matrix, Nat.card_fin] at hl
    exact (not_le_of_gt hsize) (hl.trans (Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul hd hd)))
  let i : Fin (finrank R L) := ⟨0, Module.finrank_pos⟩
  have he := congrArg ρ hC
  rw [map_sum, map_zero] at he
  apply CharP.cast_ne_zero_of_ne_of_prime k hp.out hchar.ne
  simpa [Matrix.sum_apply, hρ] using congrArg (fun M => M i i) he

/-- An orbit of sufficiently large prime period is constant. The ambient module
need not be finitely generated, only of bounded rank. -/
theorem fixed_of_large_prime_period [IsPrincipalIdealRing R]
    (f : R →+* k) (h : largePrimePeriodBound k d < p)
    {V : Type*} [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V]
    (hd : Module.rank R V ≤ d) (A : Module.End R V) (v : V) (hv : (A ^ p) v = v) :
    A v = v := by
  let w := A v - v
  have hw : (A ^ p) w = w := by
    change (A ^ p) (A v - v) = A v - v
    rw [map_sub, ← Module.End.mul_apply, ← pow_succ, pow_succ' A p,
      Module.End.mul_apply, hv]
  have hz : (∑ i ∈ range p, A ^ i) w = 0 := by
    change (∑ i ∈ range p, A ^ i) ((A - 1) v) = 0
    rw [← Module.End.mul_apply, geom_sum_mul, LinearMap.sub_apply, hv,
      Module.End.one_apply, sub_self]
  let s := (fun i : ℕ => (A ^ i) w) '' (range p : Set ℕ)
  let L := Submodule.span R s
  have hwL : w ∈ L := Submodule.subset_span ⟨0, mem_range.mpr hp.out.pos, by simp⟩
  have hs : L ≤ L.comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change A ((A ^ i) w) ∈ L
    rw [← Module.End.mul_apply, ← pow_succ']
    rcases (Nat.succ_le_of_lt (mem_range.mp hi)).eq_or_lt with he | hl
    · rwa [show i + 1 = p from he, hw]
    · exact Submodule.subset_span ⟨i + 1, mem_range.mpr hl, rfl⟩
  have hk : L ≤ LinearMap.ker (∑ i ∈ range p, A ^ i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, _, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, Finset.sum_mul]
    simp_rw [← pow_add, add_comm _ j, pow_add, ← Finset.mul_sum]
    rw [Module.End.mul_apply, hz, map_zero]
  let C : Module.End R L := A.restrict (fun _ hx => hs hx)
  have hc (i : ℕ) (x : L) : ((C ^ i) x : V) = (A ^ i) x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  have hc0 : ∑ i ∈ range p, C ^ i = 0 := by
    ext x
    have hx := LinearMap.mem_ker.mp (hk x.property)
    simpa only [LinearMap.sum_apply, Submodule.coe_sum, hc, LinearMap.zero_apply,
      Submodule.coe_zero] using hx
  have : Module.Finite R L := Module.Finite.iff_fg.mpr
    (Submodule.fg_span ((range p).finite_toSet.image _))
  have hdL : finrank R L ≤ d := by
    have hl := L.rank_le.trans hd
    rw [← finrank_eq_rank] at hl
    exact_mod_cast hl
  by_contra hn
  have : Nontrivial L := ⟨⟨⟨w, hwL⟩, 0, fun he => sub_ne_zero.mpr hn
    (congrArg (fun x : L => (x : V)) he)⟩⟩
  exact geom_sum_ne_zero_of_large_prime f h hdL C hc0

/-- The bound works simultaneously for every power of the prime, over the
fraction field of the principal ideal ring. -/
theorem fixed_of_large_prime_pow_period [IsPrincipalIdealRing R]
    (f : R →+* k) (h : largePrimePeriodBound k d < p)
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (hd : finrank F V ≤ d) (A : Module.End F V) (v : V) (n : ℕ)
    (hv : (A ^ (p ^ n)) v = v) : A v = v := by
  let : Module R V := Module.compHom V (algebraMap R F)
  have : IsScalarTower R F V := IsScalarTower.of_compHom R F V
  have := Module.IsTorsionFree.trans_faithfulSMul R F V
  have hr : Module.rank R V ≤ d := by
    rw [← IsFractionRing.rank_right_eq R F V, ← finrank_eq_rank]
    exact_mod_cast hd
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ, pow_mul] at hv
    apply ih
    exact fixed_of_large_prime_period f h hr ((A ^ (p ^ n)).restrictScalars R) v
      (by simpa only [Module.End.coe_pow, LinearMap.coe_restrictScalars] using hv)

/-- In a finite-dimensional algebra, an intertwiner between sufficiently large
prime powers of units already intertwines the units themselves. -/
theorem intertwine_of_large_prime_pow [IsPrincipalIdealRing R]
    (f : R →+* k) (h : largePrimePeriodBound k d < p)
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    {B : Type*} [Ring B] [Algebra F B] [Module.Finite F B]
    (hd : finrank F B ≤ d) (x y : Bˣ) (z : B) (n : ℕ)
    (he : ↑(x ^ (p ^ n)) * z = z * ↑(y ^ (p ^ n))) : (x : B) * z = z * (y : B) := by
  let A : Module.End F B := (LinearMap.mulLeft F (x : B)).comp (LinearMap.mulRight F (↑y⁻¹ : B))
  have ha (j : ℕ) : (A ^ j) z = ↑(x ^ j) * z * ↑((y ^ j)⁻¹) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ' x, pow_succ' y, mul_inv_rev]
      simp [A, mul_assoc]
  have hz : (A ^ (p ^ n)) z = z := by rw [ha, he, mul_assoc, Units.mul_inv, mul_one]
  have h1 := fixed_of_large_prime_pow_period f h hd A z n hz
  simpa [A, mul_assoc] using congrArg (fun b => b * (y : B)) h1

/-- The power map is injective on the entire unit group, with no commutativity
assumption on the units. -/
theorem injective_large_prime_pow [IsPrincipalIdealRing R]
    (f : R →+* k) (h : largePrimePeriodBound k d < p)
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    {B : Type*} [Ring B] [Algebra F B] [Module.Finite F B]
    (hd : finrank F B ≤ d) (n : ℕ) : Function.Injective (fun x : Bˣ => x ^ (p ^ n)) := by
  intro x y he
  change x ^ (p ^ n) = y ^ (p ^ n) at he
  apply Units.ext
  simpa using intertwine_of_large_prime_pow f h hd x y 1 n (by rw [he, one_mul, mul_one])

end Langlands
