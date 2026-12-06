import Langlands.Group.GL.ComplexSphericalIntertwining
import Langlands.Representation.Twist.RealPower
import Mathlib.Analysis.SpecificLimits.Normed
import Langlands.Covering.KazhdanPatterson.KPSimpleIntertwiner

/-! # The rank-one complex spherical intertwining integral -/

noncomputable section

open MeasureTheory Matrix
open scoped NNReal ENNReal

namespace Langlands.GeneralLinear.ComplexSpherical

open Iwasawa
open PositiveSpherical (iwasawaExponent maximalCompact residueUnit permuteExponent
  ne_of_succ lt_of_succ transvectionUnit_mem_upperUnipotent
  transvectionUnit_mem_maximalCompact permutation_mem_maximalCompact
  permutation_inv_conj_mem_upperUnipotent_of_entry transvection_conj_entry
  torus_conj_transvection permutation_inv_conj_torus residueAbsoluteNNReal_zpow_inv)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology

/-- The Weyl translate of an exponent character, including the inversion-root modulus. -/
def weylAction (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (w : Equiv.Perm (Fin (m + 1)))
    (χ : ExponentCharacter m) : ExponentCharacter m :=
  χ.comp (permuteExponent w) * positiveUnitsToComplex.comp (PositiveSpherical.inversionModulus F w)

/-- The normalized complex root value `χ(e_i - e_j) q^(j-i)`. -/
def rootValue (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (χ : ExponentCharacter m) (i j : Fin (m + 1)) : ℂˣ :=
  χ (Multiplicative.ofAdd (Pi.single i 1 - Pi.single j 1)) *
    positiveUnitsToComplex (residueUnit F ^ ((j.val : ℤ) - (i.val : ℤ)))

private theorem norm_positiveUnitsToComplex (x : ℝ≥0ˣ) :
    Units.map (nnnormHom : ℂ →*₀ ℝ≥0).toMonoidHom (positiveUnitsToComplex x) = x := by
  apply Units.ext
  apply NNReal.eq
  change ‖(positiveUnitsToComplex x : ℂ)‖ = _
  rw [coe_positiveUnitsToComplex, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (NNReal.coe_nonneg _)]

@[simp]
theorem normCharacter_weylAction (w : Equiv.Perm (Fin (m + 1))) (χ : ExponentCharacter m) :
    normCharacter (weylAction F w χ) = PositiveSpherical.weylAction F w (normCharacter χ) := by
  apply MonoidHom.ext
  intro lam
  unfold normCharacter Langlands.PositiveCharacter.normCharacter weylAction PositiveSpherical.weylAction
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul, norm_positiveUnitsToComplex]

@[simp]
theorem norm_rootValue (χ : ExponentCharacter m) (i j : Fin (m + 1)) :
    ‖(rootValue F χ i j : ℂ)‖ = (PositiveSpherical.rootValue F (normCharacter χ) i j : ℝ≥0) := by
  have h : Units.map (nnnormHom : ℂ →*₀ ℝ≥0).toMonoidHom (rootValue F χ i j) =
      PositiveSpherical.rootValue F (normCharacter χ) i j := by
    simp only [rootValue, PositiveSpherical.rootValue, map_mul, norm_positiveUnitsToComplex]
    rfl
  exact congrArg (fun x : ℝ≥0ˣ => ((x : ℝ≥0) : ℝ)) h

section Simple

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

/-- The Iwasawa exponent on the shell where `π^j c` is an integral unit. -/
theorem iwasawaExponent_simpleReflection (c : F) (hc : c ≠ 0) (j : ℕ)
    (hj : ValuativeRel.valuation F ((π : F) ^ j * c) = 1) :
    iwasawaExponent hπ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
      PositiveSpherical.transvectionUnit k k' (ne_of_succ hk) c) = j • (Pi.single k 1 - Pi.single k' 1) := by
  funext i
  let a : ℝ≥0ˣ := Units.mk0 2 (by norm_num)
  let χi : PositiveSpherical.ExponentCharacter m := {
    toFun lam := a ^ (Multiplicative.toAdd lam i)
    map_one' := zpow_zero _
    map_mul' x y := by
      simp only [toAdd_mul, Pi.add_apply, _root_.zpow_add] }
  have he := PositiveSpherical.spherical_permutation_inv_mul_transvectionUnit hk hπ χi hc j hj
  simp only [PositiveSpherical.spherical, χi, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at he
  rw [← ENNReal.coe_pow, ENNReal.coe_inj, ← Units.val_pow_eq_pow_val, Units.val_inj,
    ← zpow_natCast, ← _root_.zpow_mul] at he
  have ha : 1 < a := Units.val_lt_val.mp (by change (1 : ℝ≥0) < 2; norm_num)
  simpa only [Pi.smul_apply, nsmul_eq_mul, mul_comm] using (zpow_right_strictMono ha).injective he

variable [MeasurableSpace F] [BorelSpace F]

omit [BorelSpace F] in
/-- Right maximal compact invariance is inherited by the integral. -/
theorem intertwining_mul_integral (μF : Measure F) (w : Equiv.Perm (Fin (m + 1)))
    {Φ : GeneralLinear (m + 1) F → ℂ} (hΦ : ∀ g, ∀ k ∈ maximalCompact F m, Φ (g * k) = Φ g)
    (y : GeneralLinear (m + 1) F) {k₀ : GeneralLinear (m + 1) F} (hk₀ : k₀ ∈ maximalCompact F m) :
    intertwining μF w Φ (y * k₀) = intertwining μF w Φ y := by
  unfold intertwining
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only [intertwiningIntegrand, ← mul_assoc, hΦ _ _ hk₀]

include hk in
/-- A simple intertwining integral preserves upper unipotent invariance. -/
theorem intertwining_simpleReflection_unipotent_mul (μF : Measure F) [μF.IsAddLeftInvariant]
    {Φ : GeneralLinear (m + 1) F → ℂ}
    (hΦ : ∀ u ∈ upperUnipotent (m + 1) F, ∀ g, Φ (u * g) = Φ g)
    {u : GeneralLinear (m + 1) F} (hu : u ∈ upperUnipotent (m + 1) F)
    (y : GeneralLinear (m + 1) F) :
    intertwining μF (simpleReflection k k') Φ (u * y) =
      intertwining μF (simpleReflection k k') Φ y := by
  rw [intertwining_simpleReflection μF hk, intertwining_simpleReflection μF hk]
  let g (c : F) := (permutation (m + 1) F (simpleReflection k k'))⁻¹ *
    PositiveSpherical.transvectionUnit k k' (ne_of_succ hk) c
  calc
    (∫ c, Φ (g c * (u * y)) ∂μF) = ∫ c, Φ (g (u k k' + c) * y) ∂μF := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
      have hN : PositiveSpherical.transvectionUnit k k' (ne_of_succ hk) c * u *
          (PositiveSpherical.transvectionUnit k k' (ne_of_succ hk) (u k k' + c))⁻¹ ∈ upperUnipotent (m + 1) F :=
        mul_mem (mul_mem (transvectionUnit_mem_upperUnipotent (lt_of_succ hk) c) hu)
          (inv_mem (transvectionUnit_mem_upperUnipotent (lt_of_succ hk) _))
      have hv := permutation_inv_conj_mem_upperUnipotent_of_entry hk hN
        (transvection_conj_entry hk hu c)
      change Φ (g c * (u * y)) = Φ (g (u k k' + c) * y)
      rw [← hΦ _ hv (g (u k k' + c) * y)]
      congr 1
      dsimp only [g]
      group
    _ = ∫ c, Φ (g c * y) ∂μF := integral_add_left_eq_self (fun c => Φ (g c * y)) (u k k' : F)

include hk in
/-- Diagonal covariance of the simple integral, with the Jacobian in `weylAction`. -/
theorem intertwining_simpleReflection_torus_mul (μF : Measure F) [μF.IsAddHaarMeasure]
    (χ : ExponentCharacter m) (lam : Fin (m + 1) → ℤ) (y : GeneralLinear (m + 1) F) :
    intertwining μF (simpleReflection k k') (spherical hπ χ) (torus π lam * y) =
      (weylAction F (simpleReflection k k') χ (Multiplicative.ofAdd lam) : ℂ) *
        intertwining μF (simpleReflection k k') (spherical hπ χ) y := by
  rw [intertwining_simpleReflection μF hk, intertwining_simpleReflection μF hk]
  let s := simpleReflection k k'
  let a : Fˣ := π ^ (lam k' - lam k)
  let g (c : F) := (permutation (m + 1) F s)⁻¹ * PositiveSpherical.transvectionUnit k k' (ne_of_succ hk) c
  let f (c : F) := spherical hπ χ (g c * y)
  let A : ℂ := χ (Multiplicative.ofAdd fun i => lam (s i))
  calc
    (∫ c, spherical hπ χ (g c * (torus π lam * y)) ∂μF) =
        ∫ c, A * f ((a : F) * c) ∂μF := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
      dsimp only [A, f, g, a, s]
      rw [← spherical_torus_mul, ← torus_conj_transvection hk, ← permutation_inv_conj_torus]
      congr 1
      group
    _ = _ := by
      rw [integral_const_mul, Langlands.KazhdanPatterson.integral_mul_left_scaling μF f a.ne_zero, ← mul_assoc]
      simp only [weylAction, MonoidHom.mul_apply, MonoidHom.comp_apply,
        PositiveSpherical.inversionModulus_simpleReflection hk, Units.val_mul,
        coe_positiveUnitsToComplex, a, residueAbsoluteNNReal_zpow_inv hπ, toAdd_ofAdd]
      rfl

include hk in
/-- The simple intertwining integral is proportional to the Weyl-translated spherical function. -/
theorem intertwining_simpleReflection_spherical (μF : Measure F) [μF.IsAddHaarMeasure]
    (χ : ExponentCharacter m) (g : GeneralLinear (m + 1) F) :
    intertwining μF (simpleReflection k k') (spherical hπ χ) g =
      intertwining μF (simpleReflection k k') (spherical hπ χ) 1 *
        spherical hπ (weylAction F (simpleReflection k k') χ) g :=
  eq_mul_spherical hπ
    (fun _ hu y => intertwining_simpleReflection_unipotent_mul hk μF
      (fun _ hv y => spherical_unipotent_mul hπ χ y hv) hu y)
    (fun y _ hk₀ => intertwining_mul_integral μF _
      (fun g _ hk => spherical_mul_integral hπ χ g hk) y hk₀)
    (intertwining_simpleReflection_torus_mul hπ hk μF χ) g

end Simple

end Langlands.GeneralLinear.ComplexSpherical
