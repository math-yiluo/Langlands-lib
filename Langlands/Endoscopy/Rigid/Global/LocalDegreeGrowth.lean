import Langlands.Galois.CyclotomicFrobenius

/-! # Growth of local degrees at a finite place

Every open normal subgroup `V` of the absolute Galois group of the completion at a
finite place contains an open subgroup whose index in `V` is divisible by a given
positive integer: adjoin roots of unity of order `q^{dN} - 1`, where `q` is the
residue cardinality and `γ^d ∈ V` for the inverse `γ` of a geometric Frobenius lift.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Langlands.GaloisRepresentation Langlands.Global IsLocalRing NumberField
open scoped Valued

universe u

section Arithmetic

/-- `Q^N - 1 ∣ Q^k - 1` exactly when `N ∣ k`, for `Q ≥ 2`. -/
theorem pow_sub_one_dvd_pow_sub_one_iff {Q N k : ℕ} (hQ : 2 ≤ Q) (hN : 0 < N) :
    Q ^ N - 1 ∣ Q ^ k - 1 ↔ N ∣ k := by
  refine ⟨fun h => ?_, Nat.pow_sub_one_dvd_pow_sub_one Q⟩
  have hpos (n : ℕ) : 1 ≤ Q ^ n := Nat.one_le_pow _ _ (by omega)
  obtain ⟨t, s, hs_lt, rfl⟩ : ∃ t s, s < N ∧ k = N * t + s :=
    ⟨k / N, k % N, Nat.mod_lt k hN, (Nat.div_add_mod k N).symm⟩
  have hdiv : Q ^ N - 1 ∣ Q ^ (N * t) - 1 :=
    Nat.pow_sub_one_dvd_pow_sub_one Q (Dvd.intro t rfl)
  have hsplit : Q ^ (N * t + s) - 1 = Q ^ s * (Q ^ (N * t) - 1) + (Q ^ s - 1) := by
    have e1 : Q ^ (N * t + s) = Q ^ s * Q ^ (N * t) := by rw [pow_add, mul_comm]
    have e2 : Q ^ s * (Q ^ (N * t) - 1) = Q ^ s * Q ^ (N * t) - Q ^ s := Nat.mul_sub_one _ _
    have e3 : Q ^ s ≤ Q ^ s * Q ^ (N * t) := Nat.le_mul_of_pos_right _ (hpos _)
    have := hpos s
    omega
  have hs : Q ^ N - 1 ∣ Q ^ s - 1 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hdiv (Q ^ s))).mp (hsplit ▸ h)
  have hlt : Q ^ s - 1 < Q ^ N - 1 := by
    have := Nat.pow_lt_pow_right (by omega : 1 < Q) hs_lt
    have := hpos s
    omega
  have h0 : Q ^ s - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hs hlt
  have : s = 0 := by
    by_contra hne
    have := Nat.pow_lt_pow_right (by omega : 1 < Q) (Nat.pos_of_ne_zero hne)
    rw [pow_zero] at this
    omega
  rw [this, add_zero]
  exact Dvd.intro t rfl

end Arithmetic

variable {K : Type u} [Field K] [NumberField K] (v : Global.FinitePlace K)

local notation "Kv" => Global.FiniteCompletion K v
local notation "Ω" => AlgebraicClosure (Global.FiniteCompletion K v)
local notation "A" =>
  LocalGalois.extensionIntegers (Global.FiniteCompletion K v)
    (AlgebraicClosure (Global.FiniteCompletion K v))

local instance : CharZero Kv := Algebra.charZero_of_charZero K Kv

/-- The residue cardinality vanishes in the residue field of the closure. -/
private theorem residueCardinality_cast_eq_zero :
    ((residueCardinality v : ℕ) : LocalResidueClosure v) = 0 := by
  let k := ResidueField (LocalGalois.baseIntegers Kv)
  have hk : ((Nat.card k : ℕ) : k) = 0 := by
    have : Fintype k := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero k
  have hq : residueCardinality v = Nat.card k :=
    (Global.CompletionResidue.card_residueField K v).symm
  rw [hq, ← map_natCast (algebraMap k (LocalResidueClosure v)), hk, map_zero]

private theorem one_lt_residueCardinality : 1 < residueCardinality v := by
  have hq : residueCardinality v = Nat.card (ResidueField (LocalGalois.baseIntegers Kv)) :=
    (Global.CompletionResidue.card_residueField K v).symm
  rw [hq]
  exact Finite.one_lt_card

private theorem integral_of_pow_eq_one {n : ℕ} {x : Ω} (hn : n ≠ 0) (hx : x ^ n = 1) :
    x ∈ A := by
  rw [Valuation.mem_valuationSubring_iff]
  by_contra h
  push Not at h
  have hpow := one_lt_pow₀ h hn
  rw [← map_pow, hx, map_one] at hpow
  exact lt_irrefl _ hpow

/-- A positive power of the residue cardinality minus one is a unit in the
integers of the closure. -/
private theorem isUnit_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    IsUnit (((residueCardinality v ^ n - 1 : ℕ)) : A) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast,
    Nat.cast_sub (Nat.one_le_pow _ _ (by have := one_lt_residueCardinality v; omega)),
    Nat.cast_pow, residueCardinality_cast_eq_zero, zero_pow hn, Nat.cast_one, zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

/-- The inverse of a geometric Frobenius lift raises roots of unity of order prime to
the residue characteristic to the power of the residue cardinality. -/
theorem geometricFrobenius_inv_apply_of_pow_eq_one {g : Ω ≃ₐ[Kv] Ω}
    (hg : IsGeometricFrobeniusLift v g) {m : ℕ} (hm : IsUnit ((m : ℕ) : A)) (hm0 : m ≠ 0)
    {x : Ω} (hx : x ^ m = 1) : g⁻¹ x = x ^ residueCardinality v := by
  let z : A := ⟨x, integral_of_pow_eq_one v hm0 hx⟩
  have hz : z ^ m = 1 := Subtype.ext hx
  let σ := LocalGalois.integerAut Kv Ω g⁻¹
  have hgz : (σ z) ^ m = 1 := by rw [← map_pow, hz, map_one]
  have hza : (z ^ residueCardinality v) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have hres : residue A (σ z) = residue A (z ^ residueCardinality v) := by
    change localResidueAction v g⁻¹ (residue A z) = residue A (z ^ residueCardinality v)
    rw [map_pow]
    exact hg (residue A z)
  exact congrArg Subtype.val (LocalGalois.Separable.eq_of_pow_eq_one_of_sub_mem hm hgz hza
    (by rw [← residue_eq_zero_iff, map_sub, hres, sub_self]))

/-- Local degrees at a finite place can be made divisible by any positive integer. -/
theorem exists_isOpen_le_dvd_relIndex (V : Subgroup (Ω ≃ₐ[Kv] Ω)) [V.Normal]
    (hV : IsOpen (V : Set (Ω ≃ₐ[Kv] Ω))) {N : ℕ} (hN : 0 < N) :
    ∃ W : Subgroup (Ω ≃ₐ[Kv] Ω), IsOpen (W : Set (Ω ≃ₐ[Kv] Ω)) ∧ W ≤ V ∧
      N ∣ W.relIndex V := by
  classical
  let g : Ω ≃ₐ[Kv] Ω := geometricFrobeniusLift v
  have hg : IsGeometricFrobeniusLift v g := geometricFrobeniusLift_spec v
  set q := residueCardinality v
  have hq : 1 < q := one_lt_residueCardinality v
  -- a power of `g⁻¹` lies in `V`
  have : Finite ((Ω ≃ₐ[Kv] Ω) ⧸ V) := V.quotient_finite_of_isOpen hV
  set d := V.index
  have hd : d ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hγV : g⁻¹ ^ d ∈ V := V.pow_index_mem g⁻¹
  -- roots of unity of order `m = q^{dN} - 1`
  set m := q ^ (d * N) - 1
  have hdN : d * N ≠ 0 := Nat.mul_ne_zero hd hN.ne'
  have hQ : 2 ≤ q ^ d := by
    have := Nat.pow_le_pow_left hq.le d
    have := Nat.one_lt_pow hd hq
    omega
  have hm0 : m ≠ 0 := by
    have := Nat.one_lt_pow hdN hq
    omega
  have hmu : IsUnit ((m : ℕ) : A) := isUnit_pow_sub_one v hdN
  have : NeZero m := ⟨hm0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω m
  have hact (n : ℕ) {x : Ω} (hx : x ^ m = 1) : (g⁻¹ ^ n) x = x ^ q ^ n := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      have hxq : (x ^ q) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
      rw [pow_succ, AlgEquiv.mul_apply, geometricFrobenius_inv_apply_of_pow_eq_one v hg hmu hm0 hx,
        ih hxq, ← pow_mul, pow_succ, mul_comm q]
  -- the stabilizer of `ζ` is normal, since every root of unity of order `m` is a power of `ζ`
  set Stab := MulAction.stabilizer (Ω ≃ₐ[Kv] Ω) ζ
  have hStab : Stab.Normal := by
    refine ⟨fun σ hσ τ => ?_⟩
    have hσ' : σ ζ = ζ := hσ
    have hτ : (τ⁻¹ ζ) ^ m = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hτ
    change (τ * σ * τ⁻¹) ζ = ζ
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hk, map_pow, hσ', hk,
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  set W := V ⊓ Stab
  have hW : W.Normal := inferInstance
  refine ⟨W, hV.inter (stabilizer_isOpen_of_isIntegral (K := Kv) ζ), inf_le_left, ?_⟩
  -- the class of `g⁻¹ ^ d` has order exactly `N` in `V ⧸ W`
  have hWV : (W.subgroupOf V).Normal := Subgroup.Normal.subgroupOf hW V
  let x : V ⧸ W.subgroupOf V := QuotientGroup.mk ⟨g⁻¹ ^ d, hγV⟩
  have hx (k : ℕ) : x ^ k = 1 ↔ N ∣ k := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    change (g⁻¹ ^ d) ^ k ∈ W ↔ N ∣ k
    rw [← pow_mul, Subgroup.mem_inf]
    have hmem : g⁻¹ ^ (d * k) ∈ V := by rw [pow_mul]; exact V.pow_mem hγV k
    simp only [hmem, true_and]
    change (g⁻¹ ^ (d * k)) ζ = ζ ↔ N ∣ k
    rw [hact _ hζ.pow_eq_one, ← pow_sub_one_dvd_pow_sub_one_iff hQ hN, ← pow_mul, ← pow_mul]
    change _ ↔ m ∣ _
    rw [← hζ.pow_eq_one_iff_dvd]
    have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0
    have h1 : 1 ≤ q ^ (d * k) := Nat.one_le_pow _ _ (by omega)
    constructor
    · intro h
      have : ζ ^ (q ^ (d * k) - 1) * ζ = 1 * ζ := by
        rw [← pow_succ, Nat.sub_add_cancel h1, h, one_mul]
      exact mul_right_cancel₀ hζ0 this
    · intro h
      rw [← Nat.sub_add_cancel h1, pow_succ, h, one_mul]
  have horder : orderOf x = N :=
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hx N).mpr dvd_rfl))
      ((hx _).mp (pow_orderOf_eq_one x))
  rw [← horder]
  exact orderOf_dvd_natCard x

end Langlands.Endoscopy.Rigid.Global
