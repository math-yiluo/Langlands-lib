import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLifts

/-! # The normalized absolute value and the split logarithm of a Levi -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.LinearLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R} {K : Type*} [RCLike K]

/-- Archimedean absolute value normalized for additive Haar measure. -/
def localAbs (a : K) : ℝ := ‖a‖ ^ Module.finrank ℝ K

@[simp] theorem localAbs_real (a : ℝ) : localAbs a = |a| := by
  simp [localAbs, Real.norm_eq_abs]

@[simp] theorem localAbs_complex (a : ℂ) : localAbs a = ‖a‖ ^ 2 := by
  simp [localAbs]

theorem localAbs_mul (a b : K) : localAbs (a*b) = localAbs a * localAbs b := by
  rw [localAbs, localAbs, localAbs, norm_mul, mul_pow]

theorem localAbs_pos (a : Kˣ) : 0 < localAbs (a : K) :=
  pow_pos (norm_pos_iff.mpr a.ne_zero) _

variable (χ : P.leviSubgroup →* Kˣ) (hχ : Continuous χ)

/-- The restriction of the logarithmic absolute value to the exponential split part. -/
def logAbsAdd : P.splitPart →+ ℝ where
  toFun X := Real.log (localAbs (χ (P.splitPartExp X) : K))
  map_zero' := by simp [P.splitPartExp_zero, localAbs]
  map_add' X Y := by
    rw [P.splitPartExp_add, map_mul, Units.val_mul, localAbs_mul,
      Real.log_mul (localAbs_pos _).ne' (localAbs_pos _).ne']

include hχ in
theorem continuous_logAbsAdd : Continuous (logAbsAdd χ) := by
  have h : Continuous (fun X => (χ (P.splitPartExp X) : K)) :=
    Units.continuous_val.comp (hχ.comp P.continuous_splitPartExp)
  exact (h.norm.pow (Module.finrank ℝ K)).log fun _ => (localAbs_pos _).ne'

/-- Real weight of a continuous character of the full Levi. -/
def characterWeight : Module.Dual ℝ P.splitPart :=
  ((logAbsAdd χ).toRealLinearMap (continuous_logAbsAdd χ hχ)).toLinearMap

theorem characterWeight_apply (X : P.splitPart) :
    characterWeight χ hχ X = Real.log (localAbs (χ (P.splitPartExp X) : K)) := rfl

include hχ in
theorem norm_of_zeroLevi {z : P.leviSubgroup} (hz : (z : G) ∈ P.zeroLeviSubgroup) :
    ‖(χ z : K)‖ = 1 := by
  let ν : Kˣ →* ℝˣ := Units.map (normHom (α := K)).toMonoidHom
  have hν : Continuous ν := (continuous_norm : Continuous (fun x : K => ‖x‖)).units_map
  have e : (ν (χ z)) ^ 2 = 1 := hz.choose_spec (ν.comp χ) (hν.comp hχ)
  have e' : ‖(χ z : K)‖ ^ 2 = 1 := by
    change ((ν (χ z) : ℝ)) ^ 2 = 1
    rw [← Units.val_pow_eq_pow_val, e, Units.val_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp e'

theorem character_splitCoord (z : P.leviSubgroup) :
    localAbs (χ z : K) = Real.exp (characterWeight χ hχ (P.splitCoord z)) := by
  rw [characterWeight_apply, Real.exp_log (localAbs_pos _)]
  let a := P.splitPartExp (P.splitCoord z)
  have h : localAbs (χ (z * a⁻¹) : K) = 1 := by
    rw [localAbs, norm_of_zeroLevi χ hχ (P.mul_splitPartExp_inv_mem z), one_pow]
  calc
    _ = localAbs (χ (z * a⁻¹ * a) : K) := by rw [inv_mul_cancel_right]
    _ = _ := by rw [map_mul, Units.val_mul, localAbs_mul, h, one_mul]

theorem log_character_splitCoord (z : P.leviSubgroup) :
    Real.log (localAbs (χ z : K)) = characterWeight χ hχ (P.splitCoord z) := by
  rw [character_splitCoord χ hχ, Real.log_exp]

/-- The defining equations on all real continuous characters determine the split coordinate. -/
theorem splitCoord_eq_iff (z : P.leviSubgroup) (X : P.splitPart) :
    P.splitCoord z = X ↔ ∀ (c : P.leviSubgroup →* ℝˣ) (hc : Continuous c),
      |(c z : ℝ)| = Real.exp (characterWeight c hc X) := by
  constructor
  · rintro rfl c hc
    simpa only [localAbs_real] using character_splitCoord c hc z
  · intro he
    have hm : ((z * (P.splitPartExp X)⁻¹ : P.leviSubgroup) : G) ∈ P.zeroLeviSubgroup := by
      refine ⟨(z * (P.splitPartExp X)⁻¹).property, fun c hc => ?_⟩
      have e := he c hc
      rw [characterWeight_apply, Real.exp_log (localAbs_pos _), localAbs_real] at e
      have es : c z ^ 2 = c (P.splitPartExp X) ^ 2 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← sq_abs, e, sq_abs]
      change c (z * (P.splitPartExp X)⁻¹) ^ 2 = 1
      rw [map_mul, map_inv, mul_pow, inv_pow, es, mul_inv_cancel]
    simpa only [inv_mul_cancel_right] using P.splitCoord_mul_splitPartExp hm X

namespace WeylLift

variable (g : G) (h : P.splitPart.map (R.ad g) = Q.splitPart)

/-- Pullback of the entire Levi character by the chosen representative. -/
def pullCharacter : Q.leviSubgroup →* Kˣ := χ.comp (fullLevi g h).toMulEquiv.toMonoidHom

include hχ in
theorem continuous_pullCharacter : Continuous (pullCharacter χ g h) :=
  hχ.comp (fullLevi g h).continuous

theorem characterWeight_pull (X : Q.splitPart) :
    characterWeight (pullCharacter χ g h) (continuous_pullCharacter χ hχ g h) X =
      characterWeight χ hχ ((ofSplit g h).split X) := by
  rw [characterWeight_apply, characterWeight_apply]
  change Real.log (localAbs (χ (fullLevi g h (Q.splitPartExp X)) : K)) = _
  rw [fullLevi_splitPartExp]

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
