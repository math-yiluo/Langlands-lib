import Langlands.Global.Arithmetic.AlmostEverywherePowerHalfProof
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Local and global powers of elements and units of number fields -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.Arithmetic.LocalGlobalUnitPowers

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- **Kummer descent.** If `K` contains a primitive `n`-th root of unity, an element of `Kˣ`
that is an `n`-th power in almost every finite completion is an `n`-th power in `Kˣ`. -/
theorem exists_pow_eq_of_eventually_pow {n : ℕ} (hn : n ≠ 0) (hζ : (primitiveRoots n K).Nonempty)
    {a : Kˣ}
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ c : v.adicCompletion K, c ^ n = algebraMap K (v.adicCompletion K) a) :
    ∃ b : Kˣ, b ^ n = a := by
  obtain ⟨ζ, hζ⟩ := hζ
  rw [mem_primitiveRoots (Nat.pos_of_ne_zero hn)] at hζ
  apply PowerDescent.exists_unit_pow_eq_of_prime_power_dvd hn
  intro p r hp _ hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hζ' : IsPrimitiveRoot (ζ ^ k) (p ^ r) :=
    hζ.pow (Nat.pos_of_ne_zero hn) (by rw [hk, mul_comm])
  rw [PowerDescent.exists_unit_pow_eq_iff]
  refine LocalPowerDescent.exists_pow_eq_of_eventually_primePow hp r hζ' (h.mono ?_)
  rintro v ⟨c, hc⟩
  exact ⟨c ^ k, by rw [← pow_mul, mul_comm, ← hk, hc]⟩

omit [NumberField K] in
/-- A root in `K` of a unit of the ring of integers is a unit of the ring of integers. -/
theorem exists_unit_eq_of_pow_eq {m : ℕ} (hm : m ≠ 0) {u : (𝓞 K)ˣ} {b : K}
    (hb : b ^ m = ((u : 𝓞 K) : K)) : ∃ y : (𝓞 K)ˣ, ((y : 𝓞 K) : K) = b := by
  have hint : IsIntegral ℤ b := by
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hm)
    rw [hb]
    exact (u : 𝓞 K).isIntegral_coe
  let b' : 𝓞 K := ⟨b, hint⟩
  have hb' : b' ^ m = (u : 𝓞 K) := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow]
    exact hb
  have hunit : IsUnit b' := (isUnit_pow_iff hm).mp (hb' ▸ u.isUnit)
  exact ⟨hunit.unit, rfl⟩

/-- The inclusion of the units of the ring of integers into `Kˣ`. -/
abbrev integerUnitsMap : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom

omit [NumberField K] in
/-- A unit of the ring of integers that is an `m`-th power in `Kˣ` is the `m`-th power of a unit
of the ring of integers. -/
theorem exists_unit_pow_eq_of_integerUnitsMap {m : ℕ} (hm : m ≠ 0) {u : (𝓞 K)ˣ}
    (h : ∃ b : Kˣ, b ^ m = integerUnitsMap u) : ∃ y : (𝓞 K)ˣ, y ^ m = u := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨y, hy⟩ := exists_unit_eq_of_pow_eq (K := K) hm (u := u) (b := (b : K))
    (by rw [← Units.val_pow_eq_pow_val, hb]; rfl)
  refine ⟨y, Units.ext (RingOfIntegers.ext ?_)⟩
  rw [Units.val_pow_eq_pow_val, RingOfIntegers.coe_eq_algebraMap, map_pow,
    ← RingOfIntegers.coe_eq_algebraMap, hy, ← Units.val_pow_eq_pow_val, hb]
  rfl

/-- The local `k`-th power condition at a finite place, for an element of `Kˣ`. -/
def IsLocalPower (k : ℕ) (w : HeightOneSpectrum (𝓞 K)) (a : Kˣ) : Prop :=
  ∃ b : (w.adicCompletion K)ˣ, b ^ k = Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom a

theorem IsLocalPower.mul {k : ℕ} {w : HeightOneSpectrum (𝓞 K)} {a a' : Kˣ}
    (ha : IsLocalPower k w a) (ha' : IsLocalPower k w a') : IsLocalPower k w (a * a') := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨b', hb'⟩ := ha'
  exact ⟨b * b', by rw [mul_pow, hb, hb', map_mul]⟩

theorem IsLocalPower.pow_mul (k : ℕ) (w : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    IsLocalPower k w (a ^ k) :=
  ⟨Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom a, by rw [map_pow]⟩

/-- **Finitely many places detect powers of units.** For `m ≠ 0` and a finite set `S` of finite
places, there is a finite set `T` of finite places disjoint from `S` such that every unit of the
ring of integers that is a local `2m`-th power at every place of `T` is the `m`-th power of a unit
of the ring of integers. -/
theorem exists_finset_unit_pow_of_isLocalPower {m : ℕ} (hm : m ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), Disjoint S T ∧ ∀ u : (𝓞 K)ˣ,
      (∀ w ∈ T, IsLocalPower (2 * m) w (integerUnitsMap u)) → ∃ y : (𝓞 K)ˣ, y ^ m = u := by
  classical
  let G := (𝓞 K)ˣ
  let H : Subgroup G := (powMonoidHom (2 * m)).range
  have : Group.FG G := Group.fg_iff_monoid_fg.mpr inferInstance
  have : H.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg G (by positivity)
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let bad : G ⧸ H → Prop := fun q => ¬ ∃ y : G, y ^ m = q.out
  have hw : ∀ q : G ⧸ H, bad q →
      ∃ w : HeightOneSpectrum (𝓞 K), w ∉ S ∧ ¬ IsLocalPower (2 * m) w (integerUnitsMap q.out) := by
    intro q hq
    by_contra hcon
    push Not at hcon
    apply hq
    apply exists_unit_pow_eq_of_integerUnitsMap hm
    exact almostEverywherePowerHalfStatement K S m (Nat.pos_of_ne_zero hm) _ hcon
  choose w hwS hwloc using hw
  refine ⟨(Finset.univ.filter bad).attach.image (fun q => w q.1 (Finset.mem_filter.mp q.2).2),
    ?_, ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
    exact hwS _ _
  · intro u hu
    let q : G ⧸ H := u
    obtain ⟨⟨h, hh⟩, hout⟩ := QuotientGroup.mk_out_eq_mul H u
    obtain ⟨z, rfl⟩ := hh
    by_cases hq : bad q
    · exfalso
      apply hwloc q hq
      have hT : w q hq ∈ (Finset.univ.filter bad).attach.image
          (fun q => w q.1 (Finset.mem_filter.mp q.2).2) :=
        Finset.mem_image.mpr ⟨⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      have h1 := hu _ hT
      rw [show q.out = u * z ^ (2 * m) from hout, map_mul, map_pow]
      exact h1.mul (IsLocalPower.pow_mul _ _ _)
    · obtain ⟨y, hy⟩ := not_not.mp hq
      refine ⟨y * (z ^ 2)⁻¹, ?_⟩
      rw [mul_pow, inv_pow, ← pow_mul, hy, show q.out = u * z ^ (2 * m) from hout,
        mul_inv_cancel_right]

end Langlands.Global.Arithmetic.LocalGlobalUnitPowers
