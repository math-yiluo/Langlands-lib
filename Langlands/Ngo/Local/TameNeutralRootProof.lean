import Langlands.Ngo.Local.TameNeutralRoot
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import Langlands.Ngo.Local.TameNeutralReductionProof
import Langlands.Ngo.Local.CyclicLeadingTermProof
import Langlands.Ngo.Local.ImageDualProof

/-! # Equivariant roots of tame neutral points -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent Multiplicative

universe u v w

variable {k : Type u} [Field k] {n : ℕ}

open Polynomial in
private theorem powerSeries_root (hn : (n : k) ≠ 0) (a : PowerSeries k) (b : kˣ)
    (ha : PowerSeries.constantCoeff a = b.val ^ n) :
    ∃! z : PowerSeries k, z ^ n = a ∧ PowerSeries.constantCoeff z = b.val := by
  let f : Polynomial (PowerSeries k) := X ^ n - C a
  have hm : f.Monic := monic_X_pow_sub_C a (by rintro rfl; exact hn (by simp))
  have hd (z : PowerSeries k) (hz : PowerSeries.constantCoeff z = b.val) :
      IsUnit (f.derivative.eval z) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp only [f, map_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_natCast,
      eval_pow, eval_X, map_mul, map_natCast, map_pow, hz]
    exact mul_ne_zero hn (pow_ne_zero _ b.ne_zero)
  have h₀ : f.eval (PowerSeries.C b.val) ∈ IsLocalRing.maximalIdeal (PowerSeries k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, ha]
  obtain ⟨z, hz, hz'⟩ := HenselianLocalRing.is_henselian f hm _ h₀
    (hd _ (PowerSeries.constantCoeff_C _))
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
    map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hz'
  have he (y : PowerSeries k) : f.eval y = 0 ↔ y ^ n = a := by simp [f, sub_eq_zero]
  refine ⟨z, ⟨(he z).mp hz, hz'⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub ((he y).mpr hy) hz _ (hd y hy')
  simp [PowerSeries.isUnit_iff_constantCoeff, hy', hz']

variable {F : Type v} [Field F] [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
  [IsScalarTower (PowerSeries k) (LaurentSeries k) F]
  [FiniteDimensional (LaurentSeries k) F] (c : Coordinates k F)

private theorem tame_unit_root (hn : (n : k) ≠ 0) (t : Fˣ) (b : kˣ)
    (ht : tameOrder c t = 1) (hb : tameLeading c t = b ^ n) :
    ∃! w : Fˣ, tameOrder c w = 1 ∧ tameLeading c w = b ∧ w ^ n = t := by
  obtain ⟨a, rfl⟩ := (tameOrder_one_iff c t).mp ht
  rw [(tame_integral_spec c a).2] at hb
  obtain ⟨z, ⟨hz, hz'⟩, huniq⟩ := powerSeries_root hn (c.integerEquiv a.val) b
    (congrArg Units.val hb)
  have hu : IsUnit z := PowerSeries.isUnit_iff_constantCoeff.mpr (hz'.symm ▸ b.isUnit)
  let u := Units.map c.integerEquiv.symm.toMonoidHom hu.unit
  have he : c.integerEquiv u.val = z := c.integerEquiv.apply_symm_apply z
  refine ⟨integralUnit k F u, ⟨(tame_integral_spec c u).1, ?_, ?_⟩, ?_⟩
  · rw [(tame_integral_spec c u).2]
    apply Units.ext
    change PowerSeries.constantCoeff (c.integerEquiv u.val) = b.val
    rwa [he]
  · rw [← map_pow]
    apply congrArg (integralUnit k F)
    apply Units.ext
    apply c.integerEquiv.injective
    rw [Units.val_pow_eq_pow_val, map_pow, he, hz]
  · rintro w ⟨hw, hw', hw''⟩
    obtain ⟨v, rfl⟩ := (tameOrder_one_iff c w).mp hw
    rw [(tame_integral_spec c v).2] at hw'
    rw [← map_pow] at hw''
    have hv := integralUnit_injective k F hw''
    apply congrArg (integralUnit k F)
    apply Units.ext
    apply c.integerEquiv.injective
    rw [he]
    apply huniq
    refine ⟨?_, congrArg Units.val hw'⟩
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hv]

variable {M : Type w} [AddCommGroup M] [Module.Free ℤ M]
  {s : Module.End ℤ M} [IsAlgClosed k]

private theorem tame_residue_root (hn : (n : k) ≠ 0) (hs : s ^ n = 1)
    (p : Multiplicative M →* Fˣ) (hp : tameNeutral c s p) :
    ∃ b : Multiplicative M →* kˣ,
      (∀ x, b x ^ n = tameLeading c (p x)) ∧
      (∀ x, b (ofAdd (s x)) = b (ofAdd x)) ∧
      (∀ x, cyclicSum s n x = 0 → b (ofAdd x) = 1) := by
  have hn' : n ≠ 0 := by rintro rfl; exact hn (by simp)
  let : NeZero n := ⟨hn'⟩
  let f := (n • cyclicSum s n).toAddMonoidHom
  have hker : ∀ x ∈ f.ker, ((tameLeading c).comp p) (ofAdd x) = 1 := by
    intro x hx
    change n • cyclicSum s n x = 0 at hx
    have hx' : cyclicSum s n x = 0 := by
      apply smul_right_injective M (Int.natCast_ne_zero.mpr hn')
      simpa only [Nat.cast_smul_eq_nsmul, smul_zero] using hx
    obtain ⟨a, ha, ha'⟩ := hp x
    rw [MonoidHom.comp_apply, ← ha, (tame_integral_spec c a).2]
    exact ha' ((cyclicSum_zero_iff hs x).mp hx')
  obtain ⟨χ, hχ⟩ := (imageDual f).2.2 k ((tameLeading c).comp p) |>.mp hker
  refine ⟨χ.comp (cyclicSum s n).toAddMonoidHom.toMultiplicative, ?_, ?_, ?_⟩
  · intro x
    change χ (ofAdd (cyclicSum s n x.toAdd)) ^ n = _
    rw [← map_pow, ← ofAdd_nsmul]
    exact DFunLike.congr_fun hχ x
  · intro x
    change χ (ofAdd (cyclicSum s n (s x))) = χ (ofAdd (cyclicSum s n x))
    rw [cyclicSum_act hs]
  · intro x hx
    change χ (ofAdd (cyclicSum s n x)) = 1
    rw [hx, ofAdd_zero, map_one]

variable {c} {ζ : kˣ} {σ : F ≃ₐ[LaurentSeries k] F}

/-- Lift a compatible residual character to a neutral equivariant root. -/
theorem exists_tameNeutral_root (hn : (n : k) ≠ 0) (hs : s ^ n = 1)
    (hσ : IsGenerator c ζ σ) (p : Multiplicative M →* Fˣ)
    (he : p ∈ tameTorus s σ) (hp : tameNeutral c s p) :
    ∃ q : Multiplicative M →* Fˣ, q ∈ tameTorus s σ ∧ tameNeutral c s q ∧ q ^ n = p := by
  let : NeZero n := ⟨by rintro rfl; exact hn (by simp)⟩
  obtain ⟨b, hb, hbs, hbk⟩ := tame_residue_root c hn hs p hp
  have ho (x : Multiplicative M) : tameOrder c (p x) = 1 := by
    obtain ⟨a, ha, _⟩ := hp x.toAdd
    exact (congrArg (tameOrder c) ha.symm).trans (tame_integral_spec c a).1
  have hu (x : Multiplicative M) := tame_unit_root c hn (p x) (b x) (ho x) (hb x).symm
  choose q hq huniq using fun x => (show ∃ w : Fˣ,
      (tameOrder c w = 1 ∧ tameLeading c w = b x ∧ w ^ n = p x) ∧
      ∀ v, (tameOrder c v = 1 ∧ tameLeading c v = b x ∧ v ^ n = p x) → v = w from hu x)
  let Q : Multiplicative M →* Fˣ :=
    { toFun := q
      map_one' := (huniq 1 1 (by simp)).symm
      map_mul' := fun x y => (huniq (x * y) (q x * q y) (by
        simp only [map_mul, (hq x).1, (hq y).1, one_mul, (hq x).2.1, (hq y).2.1,
          mul_pow, (hq x).2.2, (hq y).2.2, and_self])).symm }
  refine ⟨Q, ?_, ?_, MonoidHom.ext fun x => by rw [MonoidHom.pow_apply]; exact (hq x).2.2⟩
  · intro x
    apply Eq.symm
    apply huniq
    obtain ⟨h₁, h₂⟩ := tame_rotation hσ (q (ofAdd x))
    change ∀ x, p (ofAdd (s x)) = Units.map σ.toMonoidHom (p (ofAdd x)) at he
    change tameOrder c (Units.map σ.toMonoidHom (q (ofAdd x))) = 1 ∧ _
    refine ⟨h₁.trans (hq _).1, ?_, ?_⟩
    · exact h₂.trans (by rw [(hq _).1, toAdd_one, zpow_zero, one_mul, (hq _).2.1, hbs])
    · change (Units.map σ.toMonoidHom (q (ofAdd x))) ^ n = _
      rw [← map_pow, (hq _).2.2, he]
  · intro x
    obtain ⟨a, ha⟩ := (tameOrder_one_iff c _).mp (hq (ofAdd x)).1
    refine ⟨a, ha, fun hx => ?_⟩
    rw [← (tame_integral_spec c a).2, ha, (hq _).2.1]
    exact hbk x ((cyclicSum_zero_iff hs x).mpr hx)

/-- Tame neutral points admit tame neutral roots of any degree that is a
period of the character action and is invertible in the residue field. -/
theorem tameNeutralRoot : TameNeutralRootStatement.{u,v,w} := by
  intro k _ _ F _ _ _ _ _ c ζ σ M _ _ s n hn hs hσ p he hp
  exact exists_tameNeutral_root hn hs hσ p he hp

end Langlands.Ngo.Local
