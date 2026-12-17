import Langlands.Endoscopy.Real.ProductGlobalization

/-! # Central characters at the common scale of two prescriptions -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open NumberField

universe u v w

variable {s : Shape} {D : RealData.{w} s} {K : Type u} [Field K] [NumberField K]
  {P : Problem D} {u₀ : InfinitePlace K} {T : CentralTests s K} {n : ℕ}

namespace CentralTests

/-- The only possible finite contribution on the given diagonal test subgroup. -/
def required (T : CentralTests s K) (P : Problem D) (u₀ : InfinitePlace K)
    (n : ℕ) (i : s.I) : T.test i →* ℂˣ where
  toFun z := (z.val u₀ ^ (P.initial i / 2) *
    ∏ v : Away u₀, z.val v.val ^ (P.scaled n i / 2))⁻¹
  map_one' := by simp
  map_mul' x y := by
    simp only [Subgroup.coe_mul, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib, mul_inv]
    ac_rfl

/-- Change just the prescribed character on each test subgroup. This operation
    makes no claim that the new characters arise from global data. -/
def corrected (T : CentralTests s K) (P : Problem D) (u₀ : InfinitePlace K)
    (n : ℕ) : CentralTests s K := { T with finitePart := T.required P u₀ n }

/-- A common multiple of the orders of all the diagonal test groups. -/
def modulus (T : CentralTests s K) : ℕ := ∏ i, Nat.card (T.test i)

theorem modulus_pos (T : CentralTests s K) : 0 < T.modulus := by
  apply Finset.prod_pos
  intro i _
  let _ := T.finite i
  exact Nat.card_pos

theorem pow_eq_one (T : CentralTests s K) (i : s.I) (z : T.test i) (v : InfinitePlace K)
    {m : ℕ} (hm : T.modulus ∣ m) : z.val v ^ m = 1 := by
  have hd : Nat.card (T.test i) ∣ T.modulus :=
    Finset.dvd_prod_of_mem (fun i => Nat.card (T.test i)) (Finset.mem_univ i)
  obtain ⟨l, rfl⟩ := hd.trans hm
  have he := congrArg (fun x : T.test i => x.val v) (pow_card_eq_one' (x := z))
  change (z ^ Nat.card (T.test i)).val v = 1 at he
  rw [Subgroup.coe_pow, Pi.pow_apply] at he
  rw [pow_mul, he, one_pow]

theorem required_period (T : CentralTests s K) (P : Problem D) (u₀ : InfinitePlace K)
    (n : ℕ) {m : ℕ} (hm : T.modulus ∣ m) :
    T.required P u₀ (n + 2 * m) = T.required P u₀ n := by
  funext i
  apply MonoidHom.ext
  intro z
  have he : P.scaled (n + 2 * m) i / 2 = P.scaled n i / 2 + m * P.mu i := by
    unfold Problem.scaled
    rw [add_mul, mul_assoc]
    omega
  simp only [required, MonoidHom.coe_mk, OneHom.coe_mk, he, pow_add,
    T.pow_eq_one i z _ (dvd_mul_of_dvd_left hm (P.mu i)), mul_one]

end CentralTests

theorem balanced_iff : Balanced P u₀ T n ↔ T.finitePart = T.required P u₀ n := by
  constructor
  · intro h
    funext i
    apply MonoidHom.ext
    intro z
    exact eq_inv_of_mul_eq_one_left ((mul_assoc _ _ _).symm.trans (h i z))
  · intro h i z
    rw [h, mul_assoc]
    exact inv_mul_cancel _

theorem CentralTests.balanced_corrected (T : CentralTests s K) (P : Problem D)
    (u₀ : InfinitePlace K) (n : ℕ) : Balanced P u₀ (T.corrected P u₀ n) n :=
  balanced_iff.mpr rfl

theorem balanced_period {m : ℕ} (hm : T.modulus ∣ m) :
    Balanced P u₀ T (n + 2 * m) ↔ Balanced P u₀ T n := by
  rw [balanced_iff, balanced_iff, T.required_period P u₀ n hm]

/-- The symplectic plane forces every admissible scale to be odd. -/
theorem Admissible.odd (h : Admissible P u₀ T n) : Odd n := by
  obtain ⟨i, hi⟩ := s.hasS
  obtain ⟨x, hx, _⟩ := h.2.2.2
  have hw := hx.weights i
  rw [hi] at hw
  exact (Nat.odd_mul.mp hw).1

/-- The requisite value of the finite correction at the diagonal minus one
    is independent of the admissible scale. -/
theorem Admissible.finite_minusOne (h : Admissible P u₀ T n)
    {i : s.I} (hi : s.kind i = .orthogonal) :
    T.finitePart i ⟨_, T.minusOne i hi⟩ =
      (-1 : ℂˣ) ^ (P.initial i / 2 + Fintype.card (Away u₀) * (P.mu i / 2)) := by
  obtain ⟨_, hx⟩ := P.base
  have hw := hx.weights i
  rw [hi] at hw
  have hd : 2 ∣ P.mu i := even_iff_two_dvd.mp hw.2
  rw [balanced_iff.mp h.2.2.1]
  simp only [CentralTests.required, MonoidHom.coe_mk, OneHom.coe_mk, Problem.scaled,
    Nat.mul_div_assoc _ hd, pow_mul, h.odd.neg_one_pow, Finset.prod_const,
    Finset.card_univ, pow_add, inv_neg, inv_one, ← inv_pow, mul_inv]
  simp only [← pow_mul, Nat.mul_comm]

theorem Balanced.spherical_minusOne (h : Balanced P u₀ T n) (hs : T.Spherical)
    {i : s.I} (hi : s.kind i = .orthogonal) :
    Even (P.initial i / 2 + Fintype.card (Away u₀) * (P.scaled n i / 2)) := by
  have he := h i ⟨_, T.minusOne i hi⟩
  simp only [hs i, MonoidHom.one_apply, one_mul, Finset.prod_const, Finset.card_univ,
    ← pow_mul, ← pow_add] at he
  rw [mul_comm (Fintype.card (Away u₀))]
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
  simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using congrArg Units.val he

/-- Two spherical prescriptions in consecutive degrees force the original and
    base exponents of every orthogonal plane to be even in circle coordinates. -/
theorem CommonScales.spherical_even {L : Type v} [Field L] [NumberField L]
    {u₁ : InfinitePlace L} {U : CentralTests s L}
    (hc : CommonScales P u₀ T u₁ U) (ht : T.Spherical) (hu : U.Spherical)
    (hcount : Fintype.card (Away u₁) = Fintype.card (Away u₀) + 1)
    {i : s.I} (hi : s.kind i = .orthogonal) : Even (P.initial i / 2) ∧ Even (P.mu i / 2) := by
  obtain ⟨n, _, ha, hb⟩ := hc 0
  have h := ha.2.2.1.spherical_minusOne ht hi
  have h' := hb.2.2.1.spherical_minusOne hu hi
  rw [hcount, add_mul, one_mul, ← add_assoc, Nat.even_add] at h'
  have he := h'.mp h
  have h₀ := (Nat.even_add.mp h).mpr (he.mul_left _)
  obtain ⟨_, hx⟩ := P.base
  have hw := hx.weights i
  rw [hi] at hw
  have hd : 2 ∣ P.mu i := even_iff_two_dvd.mp hw.2
  rw [Problem.scaled, Nat.mul_div_assoc _ hd, Nat.even_mul] at he
  exact ⟨h₀, he.resolve_left (Nat.not_even_iff_odd.mpr ha.odd)⟩

end Langlands.Endoscopy.Real.ProductGlobalization
