import Langlands.Correspondence.Laumon.LocalFourierInverse
import Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport

/-!
# The reflection `t ↦ -t` of `k((t))` and of the end traits

For a unit `c` of a commutative ring `R`, `laurentRescale c` is the ring automorphism
`∑ aₙ tⁿ ↦ ∑ cⁿ aₙ tⁿ` of `R((t))`, the Laurent analogue of `PowerSeries.rescale`. Over a field
it preserves the `t`-adic valuation. For `c = -1` it is the reflection `t ↦ -t`
(`laurentReflection k`). It maps the separable closure `endField k` of `k(t)` in `k((t))` onto
itself and restricts there to the coordinate reflection `endFieldReflection k`
(`laurentReflection_endField`). An extension of it to the separable closure of `k((t))`
(`laurentClosureReflection k`) maps the separable generic closure `endGenericClosure k` onto
itself (`endClosureReflection k`), and conjugation by these two extensions is compatible with
the restriction `completionRestriction k` (`completionRestriction_semilinearAutCongr`).
-/

noncomputable section

universe u

open Polynomial

namespace Langlands.Henniart.Laumon

open Langlands.Ramification.Local

section Rescale

variable {R : Type*} [CommRing R]

/-- The underlying map of `laurentRescale`. -/
private def rescaleFun (c : Rˣ) (x : LaurentSeries R) : LaurentSeries R where
  coeff n := ((c ^ n : Rˣ) : R) * x.coeff n
  isPWO_support' := x.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, ne_eq] at hn ⊢
    exact fun h => hn (by rw [h, mul_zero])

private theorem rescaleFun_coeff (c : Rˣ) (x : LaurentSeries R) (n : ℤ) :
    (rescaleFun c x).coeff n = ((c ^ n : Rˣ) : R) * x.coeff n := rfl

private theorem rescaleFun_support (c : Rˣ) (x : LaurentSeries R) :
    (rescaleFun c x).support = x.support := by
  ext n
  simp only [HahnSeries.mem_support, rescaleFun_coeff, ne_eq, Units.mul_right_eq_zero]

private theorem rescaleFun_mul (c : Rˣ) (x y : LaurentSeries R) :
    rescaleFun c (x * y) = rescaleFun c x * rescaleFun c y := by
  ext n
  rw [rescaleFun_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun ij hij => ?_
  · ext ij
    simp only [Finset.mem_antidiagonal, rescaleFun_support]
  · rw [Finset.mem_antidiagonal] at hij
    rw [rescaleFun_coeff, rescaleFun_coeff, ← hij.2.2, zpow_add, Units.val_mul]
    ring

/-- **Rescaling of Laurent series.** For a unit `c`, the ring endomorphism
`∑ aₙ tⁿ ↦ ∑ cⁿ aₙ tⁿ` of `R((t))`. -/
def laurentRescale (c : Rˣ) : LaurentSeries R →+* LaurentSeries R where
  toFun := rescaleFun c
  map_one' := by
    ext n
    rw [rescaleFun_coeff, HahnSeries.coeff_one]
    split_ifs with h
    · rw [h, zpow_zero, Units.val_one, mul_one]
    · rw [mul_zero]
  map_mul' := rescaleFun_mul c
  map_zero' := by
    ext n
    rw [rescaleFun_coeff, HahnSeries.coeff_zero, mul_zero]
  map_add' x y := by
    ext n
    rw [rescaleFun_coeff, HahnSeries.coeff_add, HahnSeries.coeff_add, rescaleFun_coeff,
      rescaleFun_coeff, mul_add]

@[simp]
theorem laurentRescale_coeff (c : Rˣ) (x : LaurentSeries R) (n : ℤ) :
    (laurentRescale c x).coeff n = ((c ^ n : Rˣ) : R) * x.coeff n := rfl

theorem laurentRescale_laurentRescale (c d : Rˣ) (x : LaurentSeries R) :
    laurentRescale c (laurentRescale d x) = laurentRescale (c * d) x := by
  ext n
  rw [laurentRescale_coeff, laurentRescale_coeff, laurentRescale_coeff, mul_zpow, Units.val_mul,
    mul_assoc]

theorem laurentRescale_one (x : LaurentSeries R) : laurentRescale 1 x = x := by
  ext n
  rw [laurentRescale_coeff, one_zpow, Units.val_one, one_mul]

/-- Rescaling of Laurent series as a ring automorphism, with inverse the rescaling by `c⁻¹`. -/
def laurentRescaleEquiv (c : Rˣ) : LaurentSeries R ≃+* LaurentSeries R :=
  RingEquiv.ofRingHom (laurentRescale c) (laurentRescale c⁻¹)
    (RingHom.ext fun x => by
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [laurentRescale_laurentRescale, mul_inv_cancel, laurentRescale_one])
    (RingHom.ext fun x => by
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [laurentRescale_laurentRescale, inv_mul_cancel, laurentRescale_one])

@[simp]
theorem laurentRescaleEquiv_apply (c : Rˣ) (x : LaurentSeries R) :
    laurentRescaleEquiv c x = laurentRescale c x := rfl

/-- On power series, rescaling of Laurent series is `PowerSeries.rescale`. -/
theorem laurentRescale_ofPowerSeries (c : Rˣ) (f : PowerSeries R) :
    laurentRescale c (HahnSeries.ofPowerSeries ℤ R f) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.rescale (c : R) f) := by
  ext n
  rw [laurentRescale_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with hn
  · rw [mul_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    rw [PowerSeries.coeff_rescale, Int.natAbs_natCast, zpow_natCast, Units.val_pow_eq_pow_val]

end Rescale

section Valuation

variable {K : Type*} [Field K]

/-- Rescaling preserves the `t`-adic valuation. -/
theorem valued_laurentRescale (c : Kˣ) (x : LaurentSeries K) :
    (Valued.v (laurentRescale c x) : WithZero (Multiplicative ℤ)) = Valued.v x := by
  have key : ∀ (y : LaurentSeries K) (D : WithZero (Multiplicative ℤ)),
      (Valued.v (laurentRescale c y) : WithZero (Multiplicative ℤ)) ≤ D ↔ Valued.v y ≤ D := by
    intro y D
    by_cases hD : D = 0
    · subst hD
      simp only [le_zero_iff, map_eq_zero]
    · rw [LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero K hD,
        LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero K hD]
      simp only [laurentRescale_coeff, Units.mul_right_eq_zero]
  exact le_antisymm ((key x _).mpr le_rfl) ((key x _).mp le_rfl)

end Valuation

section Reflection

variable (k : Type u) [Field k]

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **The reflection `t ↦ -t` of `k((t))`**: rescaling by `-1`. -/
def laurentReflection : LaurentSeries k ≃+* LaurentSeries k :=
  laurentRescaleEquiv (-1)

theorem laurentReflection_coeff (x : LaurentSeries k) (n : ℤ) :
    (laurentReflection k x).coeff n = (((-1 : kˣ) ^ n : kˣ) : k) * x.coeff n := rfl

theorem laurentReflection_laurentReflection (x : LaurentSeries k) :
    laurentReflection k (laurentReflection k x) = x := by
  change laurentRescale (-1) (laurentRescale (-1) x) = x
  rw [laurentRescale_laurentRescale, neg_one_mul, neg_neg, laurentRescale_one]

/-- The reflection preserves the valuative relation of `k((t))`. -/
theorem laurentReflection_vle_iff (a b : LaurentSeries k) :
    laurentReflection k a ≤ᵥ laurentReflection k b ↔ a ≤ᵥ b := by
  rw [Langlands.LocalField.Laurent.vle_iff, Langlands.LocalField.Laurent.vle_iff]
  change Valued.v (laurentRescale (-1) a) ≤ Valued.v (laurentRescale (-1) b) ↔ _
  rw [valued_laurentRescale, valued_laurentRescale]

theorem laurentReflection_ofPowerSeries (f : PowerSeries k) :
    laurentReflection k (HahnSeries.ofPowerSeries ℤ k f) =
      HahnSeries.ofPowerSeries ℤ k (PowerSeries.rescale (-1) f) := by
  change laurentRescale (-1) _ = _
  rw [laurentRescale_ofPowerSeries]
  rfl

theorem laurentReflection_ofPowerSeries_C (c : k) :
    laurentReflection k (HahnSeries.ofPowerSeries ℤ k (PowerSeries.C c)) =
      HahnSeries.ofPowerSeries ℤ k (PowerSeries.C c) := by
  rw [laurentReflection_ofPowerSeries]
  congr 1
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

theorem laurentReflection_ofPowerSeries_X :
    laurentReflection k (HahnSeries.ofPowerSeries ℤ k PowerSeries.X) =
      -HahnSeries.ofPowerSeries ℤ k PowerSeries.X := by
  rw [laurentReflection_ofPowerSeries, ← map_neg]
  congr 1
  ext n
  rw [PowerSeries.coeff_rescale, map_neg, PowerSeries.coeff_X]
  split_ifs with h
  · rw [h, pow_one, neg_one_mul]
  · rw [mul_zero, neg_zero]

/-- The reflection `p(t) ↦ p(-t)` of `k(t)`, induced from `Polynomial.algEquivAevalNegX`. -/
def ratFuncReflection : RatFunc k ≃+* RatFunc k :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.algEquivAevalNegX (R := k)).toRingEquiv

/-- The reflection of `k((t))` restricts on `k(t)` to `ratFuncReflection`. -/
theorem algebraMap_comp_ratFuncReflection :
    (algebraMap (RatFunc k) (LaurentSeries k)).comp (ratFuncReflection k).toRingHom =
      (laurentReflection k).toRingHom.comp (algebraMap (RatFunc k) (LaurentSeries k)) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors k[X]) (Polynomial.ringHom_ext ?_ ?_)
  · intro c
    have hC : (Polynomial.algEquivAevalNegX (R := k)) (C c) = C c := by
      rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [ratFuncReflection, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change algebraMap (RatFunc k) (LaurentSeries k) (algebraMap k[X] (RatFunc k)
      (Polynomial.algEquivAevalNegX (C c))) = _
    rw [hC, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, algebraMap_ratFunc_algebraMap,
      laurentReflection_ofPowerSeries_C]
  · have hX : (Polynomial.algEquivAevalNegX (R := k)) X = -X := by
      rw [Polynomial.algEquivAevalNegX_apply, Polynomial.aeval_X]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [ratFuncReflection, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change algebraMap (RatFunc k) (LaurentSeries k) (algebraMap k[X] (RatFunc k)
      (Polynomial.algEquivAevalNegX X)) = _
    rw [hX, map_neg, map_neg, RatFunc.algebraMap_X, algebraMap_ratFunc_X,
      laurentReflection_ofPowerSeries_X]

/-- The reflection of `k((t))` preserves the separable closure `endField k` of `k(t)`. -/
theorem laurentReflection_mem_endField (x : LaurentSeries k) (hx : x ∈ endField k) :
    laurentReflection k x ∈ endField k := by
  rw [endField, mem_separableClosure_iff] at hx ⊢
  exact IsSeparable.of_equiv_equiv (ratFuncReflection k) (laurentReflection k)
    (algebraMap_comp_ratFuncReflection k) hx

theorem laurentReflection_mem_endField_iff (x : LaurentSeries k) :
    laurentReflection k x ∈ endField k ↔ x ∈ endField k :=
  ⟨fun h => laurentReflection_laurentReflection k x ▸ laurentReflection_mem_endField k _ h,
    laurentReflection_mem_endField k x⟩

/-- The restriction of the reflection of `k((t))` to `endField k`. -/
private def endFieldLaurentReflection : endField k ≃+* endField k :=
  semilinearRestrict (laurentReflection k) (laurentReflection_mem_endField_iff k)

private theorem endFieldLaurentReflection_mem_endRing (z : endRing k) :
    endFieldLaurentReflection k z ∈ endRing k := by
  obtain ⟨f, hf⟩ := z.2
  have hf' : HahnSeries.ofPowerSeries ℤ k f = ((z : endField k) : LaurentSeries k) := hf
  refine ⟨PowerSeries.rescale (-1) f, ?_⟩
  change _ = laurentReflection k ((z : endField k) : LaurentSeries k)
  rw [← hf', laurentReflection_ofPowerSeries]

/-- The restriction of the reflection of `k((t))` to the end ring. -/
private def endRingLaurentReflection : endRing k →+* endRing k :=
  (endFieldLaurentReflection k).toRingHom.restrict (endRing k) (endRing k)
    fun z hz => endFieldLaurentReflection_mem_endRing k ⟨z, hz⟩

private theorem coe_endRingLaurentReflection (z : endRing k) :
    (((endRingLaurentReflection k z : endRing k) : endField k) : LaurentSeries k) =
      laurentReflection k ((z : endField k) : LaurentSeries k) := rfl

private theorem endResidue_endRingLaurentReflection (z : endRing k) :
    endResidue k (endRingLaurentReflection k z) = endResidue k z := by
  have h : endPowerSeriesHom k (endRingLaurentReflection k z) =
      PowerSeries.rescale (-1) (endPowerSeriesHom k z) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← laurentReflection_ofPowerSeries]
    have hz (w : endRing k) : HahnSeries.ofPowerSeries ℤ k (endPowerSeriesHom k w) =
        ((w : endField k) : LaurentSeries k) := by
      obtain ⟨f, hf⟩ := w.2
      have := congrArg Subtype.val
        ((RingEquiv.ofBijective (HahnSeries.ofPowerSeries ℤ k).rangeRestrict
          ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
            RingHom.rangeRestrict_surjective _⟩).apply_symm_apply
          ⟨((w : endField k) : LaurentSeries k), f, hf⟩)
      exact this
    rw [hz, hz, coe_endRingLaurentReflection]
  rw [endResidue, RingHom.comp_apply, RingHom.comp_apply, h]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul]

private theorem isLocalHom_endRingLaurentReflection :
    IsLocalHom (endRingLaurentReflection k) where
  map_nonunit z hz := by
    rw [isUnit_iff_endResidue_ne_zero] at hz ⊢
    rwa [endResidue_endRingLaurentReflection] at hz

private theorem endRingLaurentReflection_eq : endRingLaurentReflection k = endRingReflection k := by
  refine (existsUnique_endRingReflection k).unique
    ⟨isLocalHom_endRingLaurentReflection k, Polynomial.ringHom_ext (fun c => ?_) ?_⟩
    (endRingReflection_spec k)
  · simp only [RingHom.comp_apply, endChartCoordinate, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C]
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_endRingLaurentReflection]
    change laurentReflection k (algebraMap (RatFunc k) (LaurentSeries k)
      (algebraMap k (RatFunc k) c)) = algebraMap (RatFunc k) (LaurentSeries k)
      (algebraMap k (RatFunc k) c)
    rw [algebraMap_ratFunc_algebraMap, laurentReflection_ofPowerSeries_C]
  · simp only [RingHom.comp_apply, endChartCoordinate, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_endRingLaurentReflection]
    change laurentReflection k (algebraMap (RatFunc k) (LaurentSeries k) RatFunc.X) =
      -algebraMap (RatFunc k) (LaurentSeries k) RatFunc.X
    rw [algebraMap_ratFunc_X, laurentReflection_ofPowerSeries_X]

/-- **The reflection of `k((t))` restricts to `endFieldReflection k`.** -/
theorem laurentReflection_endField (x : endField k) :
    laurentReflection k (x : LaurentSeries k) = ((endFieldReflection k x : endField k) :
      LaurentSeries k) := by
  have h : (endFieldLaurentReflection k).toRingHom = (endFieldReflection k).toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (endRing k)) (RingHom.ext fun z => ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [endFieldReflection, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change ((endRingLaurentReflection k z : endRing k) : endField k) = _
    rw [endRingLaurentReflection_eq]
    rfl
  exact congrArg Subtype.val (RingHom.congr_fun h x)

end Reflection

section SepClosure

variable {K K' Ω Ω' : Type*} [Field K] [Field K'] [Field Ω] [Field Ω'] [Algebra K Ω]
  [Algebra K' Ω'] [IsSepClosure K Ω] [IsSepClosure K' Ω']

/-- **Extension to separable closures.** A ring isomorphism `τ₀ : K ≃+* K'` extends to a ring
isomorphism of separable closures `Ω ≃+* Ω'`: the `K`-isomorphism `IsSepClosure.equiv` for the
structure of `K`-algebra on `Ω'` given by `τ₀`. -/
def sepClosureRingEquiv (τ₀ : K ≃+* K') : Ω ≃+* Ω' :=
  letI : Algebra K Ω' := ((algebraMap K' Ω').comp τ₀.toRingHom).toAlgebra
  haveI : IsSepClosure K Ω' :=
    ⟨IsSepClosure.sep_closed K', Algebra.IsSeparable.of_equiv_equiv (A₁ := K') (B₁ := Ω')
      τ₀.symm (RingEquiv.refl Ω') (RingHom.ext fun a => by
        change algebraMap K' Ω' (τ₀ (τ₀.symm a)) = algebraMap K' Ω' a
        rw [τ₀.apply_symm_apply])⟩
  (IsSepClosure.equiv K Ω Ω').toRingEquiv

theorem sepClosureRingEquiv_algebraMap (τ₀ : K ≃+* K') (x : K) :
    sepClosureRingEquiv (Ω := Ω) (Ω' := Ω') τ₀ (algebraMap K Ω x) =
      algebraMap K' Ω' (τ₀ x) := by
  let _ : Algebra K Ω' := ((algebraMap K' Ω').comp τ₀.toRingHom).toAlgebra
  have : IsSepClosure K Ω' :=
    ⟨IsSepClosure.sep_closed K', Algebra.IsSeparable.of_equiv_equiv (A₁ := K') (B₁ := Ω')
      τ₀.symm (RingEquiv.refl Ω') (RingHom.ext fun a => by
        change algebraMap K' Ω' (τ₀ (τ₀.symm a)) = algebraMap K' Ω' a
        rw [τ₀.apply_symm_apply])⟩
  exact (IsSepClosure.equiv K Ω Ω').commutes x

end SepClosure

section Closure

variable (k : Type u) [Field k]

local notation "X̂" => LaurentSeries k
local notation "Ω̂" => SeparableClosure (LaurentSeries k)

/-- An extension of the reflection `t ↦ -t` of `k((t))` to its separable closure. -/
def laurentClosureReflection : Ω̂ ≃+* Ω̂ :=
  sepClosureRingEquiv (laurentReflection k)

theorem laurentClosureReflection_algebraMap (x : X̂) :
    laurentClosureReflection k (algebraMap X̂ Ω̂ x) = algebraMap X̂ Ω̂ (laurentReflection k x) :=
  sepClosureRingEquiv_algebraMap _ x

theorem laurentClosureReflection_algebraMap_endField (x : endField k) :
    laurentClosureReflection k (algebraMap (endField k) Ω̂ x) =
      algebraMap (endField k) Ω̂ (endFieldReflection k x) := by
  change laurentClosureReflection k (algebraMap X̂ Ω̂ (x : X̂)) =
    algebraMap X̂ Ω̂ ((endFieldReflection k x : endField k) : X̂)
  rw [laurentClosureReflection_algebraMap, laurentReflection_endField]

/-- The extended reflection preserves the separable generic closure. -/
theorem laurentClosureReflection_mem_endGenericClosure_iff (y : Ω̂) :
    laurentClosureReflection k y ∈ endGenericClosure k ↔ y ∈ endGenericClosure k := by
  have he : (algebraMap (endField k) Ω̂).comp (endFieldReflection k).toRingHom =
      (laurentClosureReflection k).toRingHom.comp (algebraMap (endField k) Ω̂) :=
    RingHom.ext fun x => (laurentClosureReflection_algebraMap_endField k x).symm
  have he' : (algebraMap (endField k) Ω̂).comp (endFieldReflection k).symm.toRingHom =
      (laurentClosureReflection k).symm.toRingHom.comp (algebraMap (endField k) Ω̂) := by
    refine RingHom.ext fun x => ?_
    apply (laurentClosureReflection k).injective
    have := RingHom.congr_fun he ((endFieldReflection k).symm x)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply] at this ⊢
    exact this.symm
  simp only [endGenericClosure, mem_separableClosure_iff]
  constructor
  · intro h
    have := IsSeparable.of_equiv_equiv (endFieldReflection k).symm
      (laurentClosureReflection k).symm he' h
    rwa [RingEquiv.symm_apply_apply] at this
  · exact IsSeparable.of_equiv_equiv (endFieldReflection k) (laurentClosureReflection k) he

/-- **The reflection of the separable generic closure**: the restriction of
`laurentClosureReflection k` to `endGenericClosure k`, an extension of `endFieldReflection k`. -/
def endClosureReflection : endGenericClosure k ≃+* endGenericClosure k :=
  semilinearRestrict (laurentClosureReflection k)
    (laurentClosureReflection_mem_endGenericClosure_iff k)

theorem coe_endClosureReflection (y : endGenericClosure k) :
    ((endClosureReflection k y : endGenericClosure k) : Ω̂) = laurentClosureReflection k y :=
  rfl

theorem endClosureReflection_algebraMap (x : endField k) :
    endClosureReflection k (algebraMap (endField k) (endGenericClosure k) x) =
      algebraMap (endField k) (endGenericClosure k) (endFieldReflection k x) :=
  Subtype.ext (laurentClosureReflection_algebraMap_endField k x)

/-- **Conjugation by the reflections commutes with restriction to the henselian end.**
Restricting `ρ̂ σ ρ̂⁻¹` to the separable generic closure gives `ρ (σ|) ρ⁻¹`, where `ρ̂` is
`laurentClosureReflection k` and `ρ` its restriction `endClosureReflection k`. -/
theorem completionRestriction_semilinearAutCongr
    (σ : Gal(Ω̂/X̂)) :
    completionRestriction k (semilinearAutCongr (laurentReflection k) (laurentClosureReflection k)
        (laurentClosureReflection_algebraMap k) σ) =
      semilinearAutCongr (endFieldReflection k) (endClosureReflection k)
        (endClosureReflection_algebraMap k) (completionRestriction k σ) := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  have hr (g : Gal(Ω̂/X̂)) (z : endGenericClosure k) :
      ((completionRestriction k g z : endGenericClosure k) : Ω̂) = g (z : Ω̂) :=
    AlgEquiv.restrictNormalHom_apply (endGenericClosure k) _ z
  rw [hr, semilinearAutCongr_apply, semilinearAutCongr_apply, coe_endClosureReflection, hr]
  rfl

end Closure

end Langlands.Henniart.Laumon
