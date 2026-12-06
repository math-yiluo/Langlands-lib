import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Global.Factors.HeckeEulerProduct

/-!
# Absolute values of the root characters at an exceptional quasicharacter

For a quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸` with real exponent `λ`, the element
`m^n [m, m']^{n(n-1)/2}` attached to a root `(i, j)` and an idele `x` lies over the diagonal
matrix with `xⁿ` in position `i` and `x⁻ⁿ` in position `j`. Its value under `ω` therefore has
absolute value `‖x‖^{n(λ_i - λ_j)}`. If `ω` is exceptional, this forces `n(λ_i - λ_{i+1}) = 1`
for every simple root, hence `n(λ_i - λ_j) = j - i`, and every root character `χ_{ij}` of `ω`
(`IsKPRootPowerHeckeCharacter`) has absolute value `‖·‖^{j-i}`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u w

section General

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

/-- The element `m^n [m, m']^{n(n-1)/2}` lies over the `n`-th power of the image of `m`, when the
images of `m` and `m'` are diagonal. -/
theorem kpNumberFieldAdelicProjection_rootPower (a b : Fin r → Ideles K)
    (m m' : D.cocycle.Extension)
    (hm : kpNumberFieldAdelicProjection D m =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) a)
    (hm' : kpNumberFieldAdelicProjection D m' =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) b) :
    kpNumberFieldAdelicProjection D (m ^ n * (m * m' * m⁻¹ * m'⁻¹) ^ (n * (n - 1) / 2)) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (a ^ n) := by
  have hcomm : a ^ n * (a * b * a⁻¹ * b⁻¹) ^ (n * (n - 1) / 2) = a ^ n := by
    rw [mul_right_comm a b, mul_inv_cancel, one_mul, mul_inv_cancel, one_pow, mul_one]
  rw [← hcomm]
  simp only [map_mul, map_pow, map_inv, hm, hm']

omit [NeZero n] in
/-- The diagonal matrix of an `n`-th power of a tuple of ideles lies in the image of
`H̃_{n,𝔸} Z̃_𝔸`. -/
theorem diagonalMatrixUnits_pow_mem_kpPowerCenterImage (a : Fin r → Ideles K) :
    GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (a ^ n) ∈
      kpPowerCenterImage K r n c :=
  ⟨a ^ n, pi_mem_scalarPiSubgroup (fun k => ⟨a k, rfl⟩), rfl⟩

/-- For a root `(i, j)` and an idele `x`, given lifts `m` of `α^∨(x)` and `m'` of `e_i(-1)` to the
cover, the element `m^n [m, m']^{n(n-1)/2}` lies in `H̃_{n,𝔸} Z̃_𝔸`. (Such lifts exist because the
projection of the cover is surjective.) -/
theorem rootPower_mem_kpPowerCenterPreimage (i j : Fin r) (x : Ideles K)
    (m m' : D.cocycle.Extension)
    (hm : kpNumberFieldAdelicProjection D m =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)
        (Pi.mulSingle i x * Pi.mulSingle j x⁻¹))
    (hm' : kpNumberFieldAdelicProjection D m' =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (Pi.mulSingle i (-1))) :
    m ^ n * (m * m' * m⁻¹ * m'⁻¹) ^ (n * (n - 1) / 2) ∈ kpPowerCenterPreimage D c := by
  change kpNumberFieldAdelicProjection D _ ∈ kpPowerCenterImage K r n c
  rw [kpNumberFieldAdelicProjection_rootPower D _ _ m m' hm hm']
  exact diagonalMatrixUnits_pow_mem_kpPowerCenterImage c _

omit [NeZero n] in
/-- The product `∏ₖ ‖tₖ‖^{λₖ}` for the tuple `t = (Pi.mulSingle i x * Pi.mulSingle j x⁻¹)ⁿ`,
`i ≠ j`, is `‖x‖^{n(λᵢ - λⱼ)}`. -/
theorem prod_full_rpow_rootPower (l : Fin r → ℝ) {i j : Fin r} (hij : i ≠ j) (x : Ideles K) :
    ∏ k, ((IdeleAbsoluteValue.full K
      (((Pi.mulSingle i x * Pi.mulSingle j x⁻¹ : Fin r → Ideles K) ^ n) k) : ℝ≥0) : ℝ) ^ l k =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ ((n : ℝ) * (l i - l j)) := by
  classical
  have hx := IdeleAbsoluteValue.full_pos K x
  have hk : ∀ k, ((IdeleAbsoluteValue.full K
      (((Pi.mulSingle i x * Pi.mulSingle j x⁻¹ : Fin r → Ideles K) ^ n) k) : ℝ≥0) : ℝ) ^ l k =
      (if k = i then ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ ((n : ℝ) * l i) else 1) *
        (if k = j then ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ (-((n : ℝ) * l j)) else 1) := by
    intro k
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl, ite_eq_right hij, mul_one, Pi.pow_apply, Pi.mul_apply,
        Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij, mul_one, map_pow,
        Units.val_pow_eq_pow_val, NNReal.coe_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    · by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_right hki, ite_eq_left rfl, one_mul, Pi.pow_apply, Pi.mul_apply,
          Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_same, one_mul, map_pow, map_inv,
          Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, NNReal.coe_pow, NNReal.coe_inv,
          ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hx.le), Real.inv_rpow hx.le,
          ← Real.rpow_neg hx.le]
      · rw [ite_eq_right hki, ite_eq_right hkj, mul_one, Pi.pow_apply, Pi.mul_apply,
          Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne hkj, mul_one, one_pow, map_one,
          Units.val_one, NNReal.coe_one, Real.one_rpow]
  rw [Finset.prod_congr rfl (fun k _ => hk k), Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _),
    ← Real.rpow_add hx]
  congr 1
  ring

variable {D c}

/-- At a quasicharacter `ω` with real exponent `λ`, the element `m^n [m, m']^{n(n-1)/2}` of a
root `(i, j)`, `i ≠ j`, and an idele `x` has `‖ω(·)‖ = ‖x‖^{n(λᵢ - λⱼ)}`. -/
theorem norm_apply_rootPower {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) {i j : Fin r} (hij : i ≠ j) (x : Ideles K)
    (m m' : D.cocycle.Extension)
    (hm : kpNumberFieldAdelicProjection D m =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)
        (Pi.mulSingle i x * Pi.mulSingle j x⁻¹))
    (hm' : kpNumberFieldAdelicProjection D m' =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (Pi.mulSingle i (-1)))
    (hY : m ^ n * (m * m' * m⁻¹ * m'⁻¹) ^ (n * (n - 1) / 2) ∈ kpPowerCenterPreimage D c) :
    ‖((ω ⟨_, hY⟩ : ℂˣ) : ℂ)‖ =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ ((n : ℝ) * (l i - l j)) := by
  rw [hl ⟨_, hY⟩ _ (kpNumberFieldAdelicProjection_rootPower D _ _ m m' hm hm')]
  exact prod_full_rpow_rootPower l hij x

/-- The root character `χ` of a root `(i, j)`, `i ≠ j`, at a quasicharacter with real exponent
`λ` has absolute value `‖·‖^{n(λᵢ - λⱼ)}`. -/
theorem IsKPRootPowerHeckeCharacter.norm_onIdeles {ω : kpPowerCenterPreimage D c →* ℂˣ}
    {l : Fin r → ℝ} (hl : IsKPEisensteinExponent D c ω l) {i j : Fin r} (hij : i ≠ j)
    {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) (x : Ideles K) :
    ‖((χ.onIdeles x : ℂˣ) : ℂ)‖ =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ ((n : ℝ) * (l i - l j)) := by
  obtain ⟨m, hm⟩ := kpNumberFieldAdelicProjection_surjective D
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)
      (Pi.mulSingle i x * Pi.mulSingle j x⁻¹))
  obtain ⟨m', hm'⟩ := kpNumberFieldAdelicProjection_surjective D
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (Pi.mulSingle i (-1)))
  have hY := rootPower_mem_kpPowerCenterPreimage D c i j x m m' hm hm'
  rw [hχ x m m' hm hm' hY]
  exact norm_apply_rootPower hl hij x m m' hm hm' hY

end General

section Exceptional

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}

/-- There is an idele of norm different from one. -/
theorem exists_full_ne_one (K : Type u) [Field K] [NumberField K] :
    ∃ x : Ideles K, ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ≠ 1 := by
  let v : NumberField.InfinitePlace K := Classical.arbitrary _
  obtain ⟨ρ, hρ⟩ := HeckeEulerProduct.exists_norm_ringHom v
  refine ⟨infiniteIdeleInclusion K v (HeckeEulerProduct.ray ρ 1), ?_⟩
  rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, HeckeEulerProduct.norm_ray ρ hρ]
  have hm : 0 < v.mult := NumberField.InfinitePlace.mult_pos
  have he : (1 : ℝ) < Real.exp 1 := by simp
  exact (one_lt_pow₀ he hm.ne').ne'

/-- At an exceptional quasicharacter with real exponent `λ`, `n(λᵢ - λᵢ₊₁) = 1` for every simple
root. -/
theorem IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq_one
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPAdelicExceptionalCharacter D c ω) (hl : IsKPEisensteinExponent D c ω l)
    {i j : Fin r} (hij : j.val = i.val + 1) :
    (n : ℝ) * (l i - l j) = 1 := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  obtain ⟨x, hx⟩ := exists_full_ne_one K
  obtain ⟨m, hm⟩ := kpNumberFieldAdelicProjection_surjective D
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)
      (Pi.mulSingle i x * Pi.mulSingle j x⁻¹))
  obtain ⟨m', hm'⟩ := kpNumberFieldAdelicProjection_surjective D
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (Pi.mulSingle i (-1)))
  have hY := rootPower_mem_kpPowerCenterPreimage D c i j x m m' hm hm'
  have h1 := norm_apply_rootPower hl hne x m m' hm hm' hY
  rw [hω i j hij x m m' hm hm' hY, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (IdeleAbsoluteValue.full_pos K x)] at h1
  have hpos := IdeleAbsoluteValue.full_pos K x
  have h2 : ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ ((n : ℝ) * (l i - l j)) =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; exact h1.symm
  have hlog := congrArg Real.log h2
  rw [Real.log_rpow hpos, Real.log_rpow hpos] at hlog
  have hlog0 : Real.log ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h | h | h
    · exact hpos.ne' h
    · exact hx h
    · linarith
  exact mul_right_cancel₀ hlog0 hlog

/-- At an exceptional quasicharacter with real exponent `λ`, `n(λᵢ - λⱼ) = j - i` for all
`i ≤ j`. -/
theorem IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq {ω : kpPowerCenterPreimage D c →* ℂˣ}
    {l : Fin r → ℝ} (hω : IsKPAdelicExceptionalCharacter D c ω)
    (hl : IsKPEisensteinExponent D c ω l) {i j : Fin r} (hij : i ≤ j) :
    (n : ℝ) * (l i - l j) = (j.val : ℝ) - i.val := by
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
  induction d generalizing j with
  | zero =>
    have : j = i := Fin.ext (by omega)
    subst this
    simp
  | succ d ih =>
    have hjm : j.val - 1 < r := by omega
    let j' : Fin r := ⟨j.val - 1, hjm⟩
    have h1 := ih (j := j') (by change i.val ≤ j.val - 1; omega) (by change j.val - 1 = _; omega)
    have h2 := hω.natCast_mul_sub_eq_one hl (i := j') (j := j)
      (by change j.val = j.val - 1 + 1; omega)
    have hj' : ((j'.val : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
      change ((j.val - 1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    calc (n : ℝ) * (l i - l j) = (n : ℝ) * (l i - l j') + (n : ℝ) * (l j' - l j) := by ring
      _ = _ := by rw [h1, h2, hj']; ring

/-- At an exceptional quasicharacter with real exponent, the root character of `(i, j)`, `i < j`,
has absolute value `‖·‖^{j-i}`. -/
theorem IsKPAdelicExceptionalCharacter.norm_rootCharacter {ω : kpPowerCenterPreimage D c →* ℂˣ}
    {l : Fin r → ℝ} (hω : IsKPAdelicExceptionalCharacter D c ω)
    (hl : IsKPEisensteinExponent D c ω l) {i j : Fin r} (hij : i < j) {χ : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) (x : Ideles K) :
    ‖((χ.onIdeles x : ℂˣ) : ℂ)‖ =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ ((j.val : ℝ) - i.val) := by
  rw [hχ.norm_onIdeles hl hij.ne x, hω.natCast_mul_sub_eq hl hij.le]

/-- At an exceptional quasicharacter, the root character of a simple root `(i, i + 1)` is the
idele norm. -/
theorem IsKPAdelicExceptionalCharacter.rootCharacter_eq {ω : kpPowerCenterPreimage D c →* ℂˣ}
    (hω : IsKPAdelicExceptionalCharacter D c ω) {i j : Fin r} (hij : j.val = i.val + 1)
    {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) (x : Ideles K) :
    ((χ.onIdeles x : ℂˣ) : ℂ) = (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) := by
  obtain ⟨m, hm⟩ := kpNumberFieldAdelicProjection_surjective D
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)
      (Pi.mulSingle i x * Pi.mulSingle j x⁻¹))
  obtain ⟨m', hm'⟩ := kpNumberFieldAdelicProjection_surjective D
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (Pi.mulSingle i (-1)))
  have hY := rootPower_mem_kpPowerCenterPreimage D c i j x m m' hm hm'
  rw [hχ x m m' hm hm' hY, hω i j hij x m m' hm hm' hY]

end Exceptional

end Langlands.KazhdanPatterson
