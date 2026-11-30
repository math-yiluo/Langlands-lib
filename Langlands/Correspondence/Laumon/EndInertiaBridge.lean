import Langlands.Correspondence.Laumon.PolynomialValuationInertia
import Langlands.Correspondence.Laumon.CompletionWildInertia
import Langlands.Correspondence.Laumon.CompletionConstants
import Langlands.Correspondence.Laumon.EndRingStages

/-!
# Inertia of the valuation on the separable generic closure of an end field

Let `k` be a finite field, `K = endField k` the henselian end field with uniformizer `t` and
`Ω = endGenericClosure k` its separable closure. For an algebraic extension `k'` of `k`, a
homomorphism `c : k' → Ω` extending the constants and an `n`-th root `ϖ` of `t`, `n ≥ 1`, the
evaluation `k'[X] → Ω` at `ϖ` makes `Ω` an extension of the function field of the affine line
over `k'`,
and the valuation of `Ω` (`endClosureValuation`, the restriction of the Library's
`closureValuation`) cuts out a maximal ideal over the origin in the integral closure of the image
of `k'[X]` (`Langlands.Correspondence.Laumon.PolynomialValuationInertia`). This module proves
that an automorphism of `Ω` in the inertia group of that ideal is an element of the inertia
group of the end field: it fixes `K` and the constants, that is, it is an automorphism of `Ω`
over `K` fixing `endUnramifiedField k`
(`exists_mem_fixingSubgroup_endUnramifiedField_of_inertia`).

The argument is given for a field `Ω` with a real-valued valuation and a homomorphism from the
end field (`ringEquiv_eq_of_inertia`): the automorphism preserves the valuation ring
(`valuation_apply_le_one_of_inertia`) and fixes the polynomials in `t`; an element of the end
ring is a polynomial in `t` up to a multiple of `t ^ m` for every `m`
(`exists_endRing_eq_endChartCoordinate_add`), so the automorphism moves it by an element of
valuation at most `v(t) ^ m` for every `m`, that is, fixes it; and a constant is moved by a
constant of valuation less than `1`, that is, by `0`.
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open IsLocalRing ValuativeRel Polynomial
open Langlands.LocalGalois Langlands.LocalGalois.SepClosed
open scoped NNReal WithZero

section Abstract

variable {k : Type u} [Field k] {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0)

/-- **Truncation in the end ring.** Every element of the end ring is a polynomial in `t` plus a
multiple of `t ^ m`, for every `m`. -/
theorem exists_endRing_eq_endChartCoordinate_add (a : endRing k) (m : ℕ) :
    ∃ (P : k[X]) (b : endRing k),
      a = endChartCoordinate k .zero P + endUniformizer k .zero ^ m * b := by
  induction m with
  | zero => exact ⟨0, a, by simp⟩
  | succ m ih =>
    obtain ⟨P, b, hab⟩ := ih
    have hdvd : endUniformizer k .zero ∣
        b - endChartCoordinate k .zero (C (endResidue k b)) := by
      rw [endRing_dvd_iff, endPowerSeriesHom_endUniformizer, PowerSeries.X_dvd_iff,
        ← endResidue_apply]
      exact endResidue_sub_endChartCoordinate_C k b
    obtain ⟨y, hy⟩ := hdvd
    have hιX : endChartCoordinate k .zero X = endUniformizer k .zero := eval₂_X _ _
    have hb : b = endChartCoordinate k .zero (C (endResidue k b)) +
        endUniformizer k .zero * y := by
      rw [← hy]
      ring
    refine ⟨P + X ^ m * C (endResidue k b), y, ?_⟩
    rw [map_add, map_mul, map_pow, hιX, pow_succ]
    calc a = endChartCoordinate k .zero P + endUniformizer k .zero ^ m * b := hab
      _ = endChartCoordinate k .zero P + endUniformizer k .zero ^ m *
          (endChartCoordinate k .zero (C (endResidue k b)) + endUniformizer k .zero * y) := by
        rw [← hb]
      _ = _ := by ring

/-- Let `j` be a homomorphism from the end ring to a field `Ω` with a real-valued valuation `v`
such that `v ∘ j ≤ 1` and `v (j t) < 1`. A ring automorphism of `Ω` that fixes the images of the
polynomials in `t` and preserves the valuation ring fixes the image of the end ring. -/
theorem ringEquiv_endRing_eq (j : endRing k →+* Ω) (hj : ∀ a, v (j a) ≤ 1)
    (hτ : v (j (endUniformizer k .zero)) < 1) (σ : Ω ≃+* Ω)
    (hfix : ∀ P : k[X], σ (j (endChartCoordinate k .zero P)) = j (endChartCoordinate k .zero P))
    (hpres : ∀ x, v x ≤ 1 → v (σ x) ≤ 1) (a : endRing k) : σ (j a) = j a := by
  by_contra hne
  have hd : 0 < v (σ (j a) - j a) :=
    zero_lt_iff.mpr ((_root_.map_ne_zero v).mpr (sub_ne_zero.mpr hne))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hd hτ
  obtain ⟨P, b, hab⟩ := exists_endRing_eq_endChartCoordinate_add a m
  have hιX : endChartCoordinate k .zero X = endUniformizer k .zero := eval₂_X _ _
  have hστ : σ (j (endUniformizer k .zero)) = j (endUniformizer k .zero) := by
    have := hfix X
    rwa [hιX] at this
  have hdiff : σ (j a) - j a = j (endUniformizer k .zero) ^ m * (σ (j b) - j b) := by
    rw [hab, RingHom.map_add j, RingHom.map_mul j, RingHom.map_pow j, map_add, map_mul, map_pow,
      hfix P, hστ]
    ring
  have hb : v (σ (j b) - j b) ≤ 1 := v.map_sub_le (hpres _ (hj b)) (hj b)
  have hle : v (σ (j a) - j a) ≤ v (j (endUniformizer k .zero)) ^ m := by
    rw [hdiff, map_mul, map_pow]
    exact mul_le_of_le_one_right zero_le hb
  exact absurd hle (not_le.mpr hm)

/-- Under the hypotheses of `ringEquiv_endRing_eq` for the restriction to the end ring of a
homomorphism `jK` from the end field, the automorphism fixes the image of the end field. -/
theorem ringEquiv_endField_eq (jK : endField k →+* Ω)
    (hj : ∀ a : endRing k, v (jK a) ≤ 1) (hτ : v (jK (endUniformizer k .zero : endRing k)) < 1)
    (σ : Ω ≃+* Ω)
    (hfix : ∀ P : k[X], σ (jK (endChartCoordinate k .zero P : endRing k)) =
      jK (endChartCoordinate k .zero P : endRing k))
    (hpres : ∀ x, v x ≤ 1 → v (σ x) ≤ 1) (z : endField k) : σ (jK z) = jK z := by
  have hR := ringEquiv_endRing_eq v (jK.comp (endRing k).subtype) hj hτ σ hfix hpres
  obtain ⟨M, hM⟩ := exists_pow_mul_mem_endRing k z
  have h1 := hR ⟨_, hM⟩
  have h2 := hR (endUniformizer k .zero)
  have hτ0 : jK (endUniformizer k .zero : endRing k) ≠ 0 :=
    (map_ne_zero_iff jK jK.injective).mpr fun h =>
      endUniformizer_ne_zero k .zero (Subtype.ext h)
  change σ (jK (((endUniformizer k .zero : endRing k) : endField k) ^ M * z)) =
    jK (((endUniformizer k .zero : endRing k) : endField k) ^ M * z) at h1
  change σ (jK (endUniformizer k .zero : endRing k)) = jK (endUniformizer k .zero : endRing k)
    at h2
  rw [map_mul, map_pow, map_mul, map_pow, h2] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ hτ0) h1

/-- Let `κ : k → Ω` be a homomorphism such that the nonzero elements of `Ω` integral over `κ`
have valuation `1`. A ring automorphism `σ` of `Ω` that fixes the image of `κ` and moves every
element integral over `κ` by an element of valuation less than `1` fixes the elements integral
over `κ`. -/
theorem ringEquiv_eq_of_isIntegralElem (κ : k →+* Ω)
    (hconst : ∀ a : Ω, κ.IsIntegralElem a → a ≠ 0 → v a = 1) (σ : Ω ≃+* Ω)
    (hk : ∀ c : k, σ (κ c) = κ c) (hin : ∀ a : Ω, κ.IsIntegralElem a → v (σ a - a) < 1)
    {a : Ω} (ha : κ.IsIntegralElem a) : σ a = a := by
  have hσa : κ.IsIntegralElem (σ a) := by
    obtain ⟨p, hp, hpa⟩ := ha
    refine ⟨p, hp, ?_⟩
    have h := Polynomial.hom_eval₂ p κ (σ : Ω →+* Ω) a
    have hcomp : (σ : Ω →+* Ω).comp κ = κ := RingHom.ext hk
    rw [hcomp, hpa, map_zero] at h
    exact h.symm
  by_contra hne
  have h1 := hconst _ (RingHom.IsIntegralElem.sub κ hσa ha) (sub_ne_zero.mpr hne)
  have h2 := hin a ha
  rw [h1] at h2
  exact lt_irrefl _ h2

section Bridge

variable {k' : Type u} [Field k'] [Algebra k k'] (jK : endField k →+* Ω) (c : k' →+* Ω)
  (ϖ : Ω) (n : ℕ)

/-- The homomorphism `k[X] → k'[X]`, `X ↦ X ^ n`, extending the constants. -/
def expandConstantHom (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) :
    k[X] →+* k'[X] :=
  (expand k' n : k'[X] →+* k'[X]).comp (mapRingHom (algebraMap k k'))

/-- If `c` extends the constants and `ϖ ^ n = t`, the image in `Ω` of a polynomial in `t` over
`k` is the value at `ϖ` of the corresponding polynomial in `X ^ n` over `k'`. -/
theorem comp_endChartCoordinate_eq
    (hck : ∀ a : k, c (algebraMap k k' a) = jK ((endConstantHom k a : endRing k) : endField k))
    (hϖ : ϖ ^ n = jK ((endUniformizer k .zero : endRing k) : endField k)) :
    (jK.comp (endRing k).subtype).comp (endChartCoordinate k .zero) =
      (eval₂RingHom c ϖ).comp (expandConstantHom k k' n) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, endChartCoordinate, coe_eval₂RingHom, eval₂_C,
      expandConstantHom, coe_mapRingHom, map_C, RingHom.coe_coe, expand_C]
    exact (hck a).symm
  · simp only [RingHom.comp_apply, endChartCoordinate, coe_eval₂RingHom, eval₂_X,
      expandConstantHom, coe_mapRingHom, map_X, RingHom.coe_coe, expand_X, eval₂_pow]
    exact hϖ.symm

variable [Algebra.IsAlgebraic k k']

/-- Let `k'` be an algebraic extension of `k` and `c : k' → Ω` a homomorphism extending the
constants. If the nonzero elements of `Ω` integral over the constants `k` have valuation `1`,
then `c` maps the nonzero elements of `k'` to elements of valuation `1`. -/
theorem valuation_eq_one_of_isAlgebraic
    (hck : ∀ a : k, c (algebraMap k k' a) = jK ((endConstantHom k a : endRing k) : endField k))
    (hconst : ∀ a : Ω, (jK.comp ((endRing k).subtype.comp (endConstantHom k))).IsIntegralElem a →
      a ≠ 0 → v a = 1)
    (a : k') (ha : a ≠ 0) : v (c a) = 1 := by
  refine hconst _ ?_ ((map_ne_zero_iff c c.injective).mpr ha)
  obtain ⟨p, hp, hpa⟩ := (Algebra.IsIntegral.isIntegral (R := k) a)
  refine ⟨p, hp, ?_⟩
  have h := Polynomial.hom_eval₂ p (algebraMap k k') c a
  have hcomp : c.comp (algebraMap k k') =
      jK.comp ((endRing k).subtype.comp (endConstantHom k)) := RingHom.ext hck
  rw [hcomp, hpa, map_zero] at h
  exact h.symm

/-- An `n`-th root of an element of valuation less than `1` has valuation less than `1`. -/
theorem valuation_lt_one_of_pow_eq {n : ℕ} {ϖ t : Ω} (hϖ : ϖ ^ n = t) (ht : v t < 1) :
    v ϖ < 1 := by
  by_contra h
  have h1 : 1 ≤ v ϖ ^ n := one_le_pow₀ (not_lt.mp h)
  rw [← map_pow, hϖ] at h1
  exact absurd ht (not_lt.mpr h1)

/-- Evaluation at a nonzero element `ϖ` of valuation less than `1` is injective when all nonzero
constants have valuation `1`. -/
theorem eval₂RingHom_injective_of_valuation (hc : ∀ a, a ≠ 0 → v (c a) = 1) (hϖ : v ϖ < 1)
    (hϖ0 : ϖ ≠ 0) : Function.Injective (eval₂RingHom c ϖ) := by
  refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
  by_contra h0
  obtain ⟨h', hfac, hX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h h0 0
  rw [C_0, sub_zero] at hfac hX
  have h1 := valuation_eval₂RingHom_eq_one v c ϖ hc hϖ hX
  rw [hfac, map_mul, map_pow, coe_eval₂RingHom, eval₂_X] at hh
  rcases mul_eq_zero.mp hh with h2 | h2
  · exact pow_ne_zero _ hϖ0 h2
  · rw [coe_eval₂RingHom] at h1
    rw [h2, map_zero] at h1
    exact zero_ne_one h1

omit [Algebra.IsAlgebraic k k'] in
/-- **Separability over `k'[X]`.** If `c` extends the constants, `ϖ ^ n = t` and `x : Ω` is a
root of a separable polynomial over `k(t)`, then `x` is a root of a polynomial over `k'[X]`
whose image over `Ω`, by the evaluation at `ϖ`, is separable. -/
theorem exists_separable_map_eval₂RingHom
    (hck : ∀ a : k, c (algebraMap k k' a) = jK ((endConstantHom k a : endRing k) : endField k))
    (hϖ : ϖ ^ n = jK ((endUniformizer k .zero : endRing k) : endField k)) {x : Ω}
    (hx : ∃ g : (RatFunc k)[X], g.Separable ∧
      eval₂ (jK.comp (algebraMap (RatFunc k) (endField k))) x g = 0) :
    ∃ f : k'[X][X], (f.map (eval₂RingHom c ϖ)).Separable ∧ eval₂ (eval₂RingHom c ϖ) x f = 0 := by
  classical
  obtain ⟨g, hg, hgx⟩ := hx
  let ρR : RatFunc k →+* Ω := jK.comp (algebraMap (RatFunc k) (endField k))
  let ρ : k[X] →+* Ω := ρR.comp (algebraMap k[X] (RatFunc k))
  have hρ : ρ = (eval₂RingHom c ϖ).comp (expandConstantHom k k' n) := by
    rw [← comp_endChartCoordinate_eq jK c ϖ n hck hϖ, RingHom.comp_assoc,
      subtype_comp_endChartCoordinate, ← RingHom.comp_assoc]
  obtain ⟨b, hb, hf₀⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors k[X]) g
  set f₀ := IsLocalization.integerNormalization (nonZeroDivisors k[X]) g
  have hmap : f₀.map ρ = C (ρ b) * g.map ρR := by
    rw [← Polynomial.map_map, hf₀, Algebra.smul_def, Polynomial.map_mul,
      Polynomial.algebraMap_apply, Polynomial.map_C]
    rfl
  have hb0 : ρ b ≠ 0 := by
    refine (map_ne_zero_iff ρR ρR.injective).mpr ?_
    exact (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr
      (nonZeroDivisors.ne_zero hb)
  refine ⟨f₀.map (expandConstantHom k k' n), ?_, ?_⟩
  · rw [Polynomial.map_map, ← hρ, hmap]
    exact Separable.unit_mul (isUnit_C.mpr (IsUnit.mk0 _ hb0)) hg.map
  · rw [eval₂_map, ← hρ, ← eval_map, hmap, eval_mul, eval_C, eval_map]
    rw [hgx, mul_zero]

/-- **The inertia group of the valuation ideal fixes the end field and the constants.** Let `Ω`
be a field with a real-valued valuation `v` and a homomorphism `jK` from the end field such that
the end ring has valuation at most `1`, the uniformizer `t` has valuation less than `1`, and the
nonzero elements integral over the constants `k` have valuation `1`. Let `k'` be an algebraic
extension of `k`, `c : k' → Ω` extending the constants and `ϖ` with `ϖ ^ n = t`, `n ≠ 0`, and
assume that every element of `Ω` is a root of a separable polynomial over `k(t)`. A ring
automorphism `σ` of `Ω` that fixes the image of `k'[X]` (evaluation at `ϖ`) and moves every
element integral over that image by an element of valuation less than `1` fixes the image of the
end field and every element integral over `k`. -/
theorem ringEquiv_eq_of_inertia
    (hj : ∀ a : endRing k, v (jK a) ≤ 1) (hτ : v (jK (endUniformizer k .zero : endRing k)) < 1)
    (hconst : ∀ a : Ω, (jK.comp ((endRing k).subtype.comp (endConstantHom k))).IsIntegralElem a →
      a ≠ 0 → v a = 1)
    (hck : ∀ a : k, c (algebraMap k k' a) = jK ((endConstantHom k a : endRing k) : endField k))
    (hn : n ≠ 0)
    (hϖ : ϖ ^ n = jK ((endUniformizer k .zero : endRing k) : endField k))
    (hsepΩ : ∀ x : Ω, ∃ g : (RatFunc k)[X], g.Separable ∧
      eval₂ (jK.comp (algebraMap (RatFunc k) (endField k))) x g = 0)
    (σ : Ω ≃+* Ω) (hσφ : ∀ h, σ (eval₂RingHom c ϖ h) = eval₂RingHom c ϖ h)
    (hσ : ∀ b : Ω, IsIntegral (eval₂RingHom c ϖ).range b → v (σ b - b) < 1) :
    (∀ z : endField k, σ (jK z) = jK z) ∧
      ∀ a : Ω, (jK.comp ((endRing k).subtype.comp (endConstantHom k))).IsIntegralElem a →
        σ a = a := by
  have hc := valuation_eq_one_of_isAlgebraic v jK c hck hconst
  have hϖlt : v ϖ < 1 := valuation_lt_one_of_pow_eq v hϖ hτ
  have hϖ0 : ϖ ≠ 0 := fun h => by
    rw [h, zero_pow hn] at hϖ
    exact (map_ne_zero_iff jK jK.injective).mpr
      (fun h0 => endUniformizer_ne_zero k .zero (Subtype.ext h0)) hϖ.symm
  have hinj := eval₂RingHom_injective_of_valuation v c ϖ hc hϖlt hϖ0
  have halg : ∀ x : Ω, ∃ f : k'[X][X], f.map (eval₂RingHom c ϖ) ≠ 0 ∧
      eval₂ (eval₂RingHom c ϖ) x f = 0 := fun x => by
    obtain ⟨f, hf, hfx⟩ := exists_separable_map_eval₂RingHom jK c ϖ n hck hϖ (hsepΩ x)
    exact ⟨f, hf.ne_zero, hfx⟩
  have hpres := fun x (hx : v x ≤ 1) =>
    valuation_apply_le_one_of_inertia v c ϖ hc hϖlt hϖ0 hinj halg σ hσ hx
  have hkey := comp_endChartCoordinate_eq jK c ϖ n hck hϖ
  have hfix : ∀ P : k[X], σ (jK (endChartCoordinate k .zero P : endRing k)) =
      jK (endChartCoordinate k .zero P : endRing k) := fun P => by
    have h := RingHom.congr_fun hkey P
    change jK (endChartCoordinate k .zero P : endRing k) = _ at h
    rw [h]
    exact hσφ _
  refine ⟨ringEquiv_endField_eq v jK hj hτ σ hfix hpres, fun a ha => ?_⟩
  have hκ : (eval₂RingHom c ϖ).comp (C.comp (algebraMap k k')) =
      jK.comp ((endRing k).subtype.comp (endConstantHom k)) := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
    exact hck a
  have hk : ∀ a : k, σ (jK.comp ((endRing k).subtype.comp (endConstantHom k)) a) =
      jK.comp ((endRing k).subtype.comp (endConstantHom k)) a := fun a => by
    rw [← hκ]
    exact hσφ _
  have hin : ∀ a : Ω, (jK.comp ((endRing k).subtype.comp (endConstantHom k))).IsIntegralElem a →
      v (σ a - a) < 1 := fun a ha => by
    refine hσ a ((isIntegralElem_iff_isIntegral_range _ a).mp ?_)
    obtain ⟨p, hp, hpa⟩ := ha
    refine ⟨p.map (C.comp (algebraMap k k')), hp.map _, ?_⟩
    rw [eval₂_map, hκ]
    exact hpa
  exact ringEquiv_eq_of_isIntegralElem v _ hconst σ hk hin ha

end Bridge

end Abstract

section Concrete

variable (k : Type u) [Field k] [Finite k]

local instance endInertiaBridgeNormedField : NontriviallyNormedField (LaurentSeries k) :=
  localNormedField (LaurentSeries k)

local instance endInertiaBridgeUltrametric : IsUltrametricDist (LaurentSeries k) :=
  localNormedField_ultrametric _

local instance endInertiaBridgeComplete : CompleteSpace (LaurentSeries k) :=
  localNormedField_complete _

local instance endInertiaBridgeResidueFinite :
    Finite (ResidueField (baseIntegers (LaurentSeries k))) :=
  localResidue_finite _

/-- The valuation of the separable generic closure of the end field: the restriction of the
Library's `closureValuation` of the separable closure of `k((t))`. -/
def endClosureValuation : Valuation (endGenericClosure k) ℝ≥0 :=
  (closureValuation (LaurentSeries k) (SeparableClosure (LaurentSeries k))).comap
    (algebraMap (endGenericClosure k) (SeparableClosure (LaurentSeries k)))

theorem endClosureValuation_apply (x : endGenericClosure k) :
    endClosureValuation k x =
      closureValuation (LaurentSeries k) (SeparableClosure (LaurentSeries k))
        (x : SeparableClosure (LaurentSeries k)) :=
  rfl

/-- The elements of the end ring have valuation at most `1`. -/
theorem endClosureValuation_endRing_le_one (a : endRing k) :
    endClosureValuation k (algebraMap (endField k) (endGenericClosure k) (a : endField k)) ≤ 1 := by
  obtain ⟨p, hp⟩ := a.2
  have h1 : ((algebraMap (endField k) (endGenericClosure k) (a : endField k) :
      endGenericClosure k) : SeparableClosure (LaurentSeries k)) =
      algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
        (HahnSeries.ofPowerSeries ℤ k p) := by
    rw [hp]
    rfl
  rw [endClosureValuation_apply, h1,
    Valuation.HasExtension.val_map_le_one_iff (vR := valuation (LaurentSeries k))]
  have h2 : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) (HahnSeries.ofPowerSeries ℤ k p) ≤
      (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) 1 := by
    rw [map_one]
    exact (LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨p, rfl⟩
  have h3 := ((ValuativeRel.isEquiv (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰)
    (valuation (LaurentSeries k))) (HahnSeries.ofPowerSeries ℤ k p) 1).mp h2
  rwa [map_one] at h3

/-- The uniformizer has valuation less than `1`. -/
theorem endClosureValuation_endUniformizer_lt_one :
    endClosureValuation k (algebraMap (endField k) (endGenericClosure k)
      ((endUniformizer k .zero : endRing k) : endField k)) < 1 :=
  closureUniformizer_lt_one k

/-- Nonzero constants have valuation `1`. -/
theorem endClosureValuation_eq_one_of_mem_endConstants {a : endGenericClosure k}
    (ha : a ∈ endConstants k) (ha0 : a ≠ 0) : endClosureValuation k a = 1 := by
  obtain ⟨d, hd, h⟩ := endConstants_pow_eq_one k ⟨a, ha⟩ (fun h => ha0 (congrArg Subtype.val h))
  have hN : Nat.card k ^ d - 1 ≠ 0 := by
    have h1 : 1 < Nat.card k := Finite.one_lt_card
    have := Nat.one_lt_pow hd.ne' h1
    omega
  have h2 := congrArg (endClosureValuation k) h
  rw [map_pow, map_one] at h2
  exact (pow_eq_one_iff_of_nonneg zero_le hN).mp h2

omit [Finite k] in
/-- Every element of the separable generic closure is a root of a separable polynomial over
`k(t)`. -/
theorem exists_separable_eval₂_ratFunc (x : endGenericClosure k) :
    ∃ g : (RatFunc k)[X], g.Separable ∧
      eval₂ ((algebraMap (endField k) (endGenericClosure k)).comp
        (algebraMap (RatFunc k) (endField k))) x g = 0 := by
  let _ : Algebra (RatFunc k) (endGenericClosure k) :=
    ((algebraMap (endField k) (endGenericClosure k)).comp
      (algebraMap (RatFunc k) (endField k))).toAlgebra
  have : IsScalarTower (RatFunc k) (endField k) (endGenericClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := isSeparable_endField k
  have : Algebra.IsSeparable (endField k) (endGenericClosure k) :=
    (endGenericClosure_isSepClosure k).separable
  have : Algebra.IsSeparable (RatFunc k) (endGenericClosure k) :=
    Algebra.IsSeparable.trans (RatFunc k) (endField k) (endGenericClosure k)
  exact ⟨minpoly (RatFunc k) x, Algebra.IsSeparable.isSeparable (RatFunc k) x, minpoly.aeval _ x⟩

/-- **Inertia of the valuation and inertia of the end field.** Let `k` be a finite field, `k'`
an algebraic extension of `k`, `c : k' → Ω` a homomorphism to the separable generic closure
`Ω = endGenericClosure k` extending the constants, and `ϖ ∈ Ω` with `ϖ ^ n = t`, `n ≠ 0`. A ring
automorphism `σ` of `Ω` that fixes the image of `k'[X]` (evaluation at `ϖ`) and moves every
element integral over that image by an element of valuation less than `1` is an element of the
inertia group of the end field: an automorphism over `endField k` fixing
`endUnramifiedField k`. Integrality over the image is stated for the ring homomorphism
(`RingHom.IsIntegralElem`). -/
theorem exists_mem_fixingSubgroup_endUnramifiedField_of_inertia {k' : Type u} [Field k']
    [Algebra k k'] [Algebra.IsAlgebraic k k'] (c : k' →+* endGenericClosure k)
    (hck : ∀ a : k, c (algebraMap k k' a) = algebraMap (endField k) (endGenericClosure k)
      ((endConstantHom k a : endRing k) : endField k))
    (ϖ : endGenericClosure k) {n : ℕ} (hn : n ≠ 0)
    (hϖ : ϖ ^ n = algebraMap (endField k) (endGenericClosure k)
      ((endUniformizer k .zero : endRing k) : endField k))
    (σ : endGenericClosure k ≃+* endGenericClosure k)
    (hσφ : ∀ h, σ (eval₂RingHom c ϖ h) = eval₂RingHom c ϖ h)
    (hσ : ∀ b : endGenericClosure k, (eval₂RingHom c ϖ).IsIntegralElem b →
      endClosureValuation k (σ b - b) < 1) :
    ∃ τ ∈ (endUnramifiedField k).fixingSubgroup, ∀ x, τ x = σ x := by
  obtain ⟨h1, h2⟩ := ringEquiv_eq_of_inertia (endClosureValuation k)
    (algebraMap (endField k) (endGenericClosure k)) c ϖ n
    (endClosureValuation_endRing_le_one k) (endClosureValuation_endUniformizer_lt_one k)
    (fun a ha ha0 => endClosureValuation_eq_one_of_mem_endConstants k ha ha0) hck hn hϖ
    (exists_separable_eval₂_ratFunc k) σ hσφ
    (fun b hb => hσ b ((isIntegralElem_iff_isIntegral_range _ b).mpr hb))
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) h1, ?_, fun x => rfl⟩
  exact (mem_fixingSubgroup_endUnramifiedField_iff k _).mpr fun a => h2 a a.2

end Concrete

end Langlands.Henniart.Laumon
