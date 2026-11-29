import Langlands.Correspondence.Laumon.Traits

/-!
# The power map `t ↦ t ^ N` of the end field

For `N ≥ 1`, substituting `t ^ N` for `t` is a ring endomorphism of the Laurent series field
`k((t))` (`laurentPowerMap`, Mathlib's `HahnSeries.embDomainRingHom` along `n ↦ N n`). It maps
rational functions to rational functions (`ratFuncPowerMap`, the substitution `X ↦ X ^ N`), and
elements separable over `k(t)` to elements separable over `k(t)`, so it restricts to a ring
endomorphism `endPowerMap` of the end field `endField k`, sending the uniformizer `t` to `t ^ N`.
-/

noncomputable section

universe u

open Polynomial

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] (N : ℕ) (hN : 0 < N)

/-- The substitution `t ↦ t ^ N` on Laurent series: `∑ aₙ tⁿ ↦ ∑ aₙ t^(N n)`. -/
def laurentPowerMap : LaurentSeries k →+* LaurentSeries k :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (N : ℤ))
    (show Function.Injective (AddMonoidHom.mulLeft (N : ℤ)) from
      fun _ _ h => mul_left_cancel₀ (by exact_mod_cast hN.ne') h)
    (fun _ _ => mul_le_mul_iff_right₀ (by exact_mod_cast hN))

include hN in
theorem laurentPowerMap_single (n : ℤ) (r : k) :
    laurentPowerMap k N hN (HahnSeries.single n r) = HahnSeries.single ((N : ℤ) * n) r :=
  HahnSeries.embDomain_single

theorem laurentPowerMap_C (c : k) :
    laurentPowerMap k N hN (HahnSeries.C c) = HahnSeries.C c :=
  HahnSeries.embDomainRingHom_C

/-- The substitution `X ↦ X ^ N` on rational functions. -/
def ratFuncPowerMap : RatFunc k →+* RatFunc k :=
  IsFractionRing.lift (A := k[X]) (K := RatFunc k)
    (g := (algebraMap k[X] (RatFunc k)).comp (expand k N).toRingHom)
    ((IsFractionRing.injective k[X] (RatFunc k)).comp
      (expand_injective hN))

theorem ratFuncPowerMap_algebraMap (p : k[X]) :
    ratFuncPowerMap k N hN (algebraMap k[X] (RatFunc k) p) =
      algebraMap k[X] (RatFunc k) (expand k N p) :=
  IsFractionRing.lift_algebraMap _ _

/-- The substitution `t ↦ t ^ N` maps the expansion of a rational function to the expansion of
its substitution `X ↦ X ^ N`. -/
theorem laurentPowerMap_algebraMap (r : RatFunc k) :
    laurentPowerMap k N hN (algebraMap (RatFunc k) (LaurentSeries k) r) =
      algebraMap (RatFunc k) (LaurentSeries k) (ratFuncPowerMap k N hN r) := by
  have h : (laurentPowerMap k N hN).comp (algebraMap (RatFunc k) (LaurentSeries k)) =
      (algebraMap (RatFunc k) (LaurentSeries k)).comp (ratFuncPowerMap k N hN) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
    rw [RingHom.comp_assoc, RingHom.comp_assoc]
    ext1
    · refine RingHom.ext fun c => ?_
      have hC : algebraMap k[X] (RatFunc k) (C c) = algebraMap k (RatFunc k) c := by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp only [RingHom.comp_apply]
      rw [ratFuncPowerMap_algebraMap, expand_C, hC, algebraMap_ratFunc_algebraMap,
        HahnSeries.ofPowerSeries_C, laurentPowerMap_C]
    · simp only [RingHom.comp_apply]
      rw [ratFuncPowerMap_algebraMap, expand_X, map_pow, map_pow, RatFunc.algebraMap_X,
        algebraMap_ratFunc_X, HahnSeries.ofPowerSeries_X, laurentPowerMap_single,
        HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  exact congr($h r)

theorem ratFuncPowerMap_X : ratFuncPowerMap k N hN RatFunc.X = RatFunc.X ^ N := by
  rw [← RatFunc.algebraMap_X, ratFuncPowerMap_algebraMap, expand_X, map_pow]

theorem ratFuncPowerMap_algebraMap_const (c : k) :
    ratFuncPowerMap k N hN (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) c := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k), ratFuncPowerMap_algebraMap,
    Polynomial.algebraMap_apply, expand_C]

/-- The substitution `t ↦ t ^ N` maps elements separable over `k(t)` to elements separable over
`k(t)`: it carries the minimal polynomial of `a` to a separable polynomial (its image under
`X ↦ X ^ N` on the coefficients) vanishing at the image of `a`. -/
theorem laurentPowerMap_mem_endField {a : LaurentSeries k} (ha : a ∈ endField k) :
    laurentPowerMap k N hN a ∈ endField k := by
  rw [endField, mem_separableClosure_iff] at ha ⊢
  have hcomp : (laurentPowerMap k N hN).comp (algebraMap (RatFunc k) (LaurentSeries k)) =
      (algebraMap (RatFunc k) (LaurentSeries k)).comp (ratFuncPowerMap k N hN) :=
    RingHom.ext (laurentPowerMap_algebraMap k N hN)
  have hroot : aeval (laurentPowerMap k N hN a)
      ((minpoly (RatFunc k) a).map (ratFuncPowerMap k N hN)) = 0 := by
    rw [aeval_def, eval₂_map, ← hcomp, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  exact (Polynomial.Separable.map ha).of_dvd (minpoly.dvd _ _ hroot)

/-- **The power map of the end field**: the substitution `t ↦ t ^ N` restricted to the end field
`endField k`. -/
def endPowerMap : endField k →+* endField k :=
  ((laurentPowerMap k N hN).comp (endField k).val.toRingHom).codRestrict (endField k)
    fun a => laurentPowerMap_mem_endField k N hN a.2

theorem coe_endPowerMap (a : endField k) :
    (endPowerMap k N hN a : LaurentSeries k) = laurentPowerMap k N hN a :=
  rfl

theorem endPowerMap_algebraMap (r : RatFunc k) :
    endPowerMap k N hN (algebraMap (RatFunc k) (endField k) r) =
      algebraMap (RatFunc k) (endField k) (ratFuncPowerMap k N hN r) :=
  Subtype.ext (laurentPowerMap_algebraMap k N hN r)

/-- The power map fixes the constants. -/
theorem endPowerMap_constant (c : k) :
    endPowerMap k N hN (algebraMap (RatFunc k) (endField k) (algebraMap k (RatFunc k) c)) =
      algebraMap (RatFunc k) (endField k) (algebraMap k (RatFunc k) c) := by
  rw [endPowerMap_algebraMap, ratFuncPowerMap_algebraMap_const]

/-- The power map sends the uniformizer `t` to `t ^ N`. -/
theorem endPowerMap_endUniformizer (e : FourierEnd) :
    endPowerMap k N hN ((endUniformizer k e : endRing k) : endField k) =
      ((endUniformizer k e : endRing k) : endField k) ^ N := by
  change endPowerMap k N hN (algebraMap (RatFunc k) (endField k) RatFunc.X) =
    (algebraMap (RatFunc k) (endField k) RatFunc.X) ^ N
  rw [endPowerMap_algebraMap, ratFuncPowerMap_X, map_pow]

/-- The power map sends the coordinate `t ^ ε` of the punctured end to its `N`-th power. -/
theorem endPowerMap_endLineCoordinate (e : FourierEnd) :
    endPowerMap k N hN (endLineCoordinate k e) = endLineCoordinate k e ^ N := by
  rw [endLineCoordinate, map_zpow₀, endPowerMap_endUniformizer, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

end Langlands.Henniart.Laumon
