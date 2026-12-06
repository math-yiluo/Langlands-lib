import Langlands.Shimura.Unitary.HarrisRankOneInductionTwist

/-! # The relative logarithm in the Harris compact picture -/

noncomputable section

open Matrix WithLp
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "V" => Fin (r + 1) → ℂ
local notation "V₂" => EuclideanSpace ℂ (Fin (r + 1))
local notation "G" => HarrisRealGroup (r + 1) I d
local notation "P" => harrisIsotropicLineStabilizer (I := I) (d := d)
local notation "K" => harrisCompactPart (n := r + 1) (I := I) (d := d)
local notation "ν" => AlgebraInvolution.multiplier (harrisArchimedeanInvolution (r + 1) I d)

private def chartMatrix : G →* A :=
  (Units.coeHom A).comp (harrisMatrixAt d)

private def inverseColumn (hr : 0 < r) (g : G) : V₂ :=
  toLp 2 (chartMatrix g⁻¹ *ᵥ harrisIsotropicColumn hr)

private theorem inverseColumn_ne_zero (hr : 0 < r) (g : G) : inverseColumn hr g ≠ 0 := by
  intro h
  have he : chartMatrix g⁻¹ *ᵥ harrisIsotropicColumn hr = 0 := congrArg (ofLp : V₂ → V) h
  have hv := (Matrix.mulVec_injective_of_isUnit (harrisMatrixAt d g⁻¹).isUnit)
    (he.trans (Matrix.mulVec_zero _).symm)
  simpa using congrFun hv (Fin.last r)

private theorem continuous_inverseColumn (hr : 0 < r) :
    Continuous (inverseColumn (d := d) hr) := by
  have hM : Continuous (fun g : G => chartMatrix g⁻¹) :=
    (Units.continuous_val.comp (continuous_harrisMatrixAt d)).comp continuous_inv
  have hv : Continuous (fun g : G => chartMatrix g⁻¹ *ᵥ harrisIsotropicColumn hr) :=
    hM.matrix_mulVec continuous_const
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (r + 1) => ℂ)).comp hv

private theorem inverseColumn_mul (hr : 0 < r) (p : P hr) (g : G) :
    inverseColumn hr ((p : G) * g) =
      (harrisIsotropicLineCharacter hr p⁻¹ : ℂ) • inverseColumn hr g := by
  unfold inverseColumn
  rw [_root_.mul_inv_rev, map_mul, ← Matrix.mulVec_mulVec]
  have hp : chartMatrix ((p⁻¹ : P hr) : G) *ᵥ harrisIsotropicColumn hr =
      (harrisIsotropicLineCharacter hr p⁻¹ : ℂ) • harrisIsotropicColumn hr :=
    harrisIsotropicLineCharacter_smul hr p⁻¹
  rw [← Subgroup.coe_inv, hp, Matrix.mulVec_smul, toLp_smul]

private theorem chartMatrix_star_mul_of_compact (k : G) (hk : k ∈ K) :
    star (chartMatrix k) * chartMatrix k = 1 := by
  rw [harrisCompactPart_eq_map] at hk
  obtain ⟨x, hx, rfl⟩ := hk
  exact _root_.mul_eq_one_comm.mp ((mem_harrisUnitaryCompact_iff x).mp hx d)

private theorem norm_toLp_mulVec_of_star_mul (a : A) (ha : star a * a = 1) (v : V) :
    ‖(toLp 2 (a *ᵥ v) : V₂)‖ = ‖(toLp 2 v : V₂)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp]
  apply congrArg Complex.re
  calc
    (a *ᵥ v) ⬝ᵥ star (a *ᵥ v) = (star v ᵥ* star a) ⬝ᵥ (a *ᵥ v) := by
      rw [dotProduct_comm, Matrix.star_mulVec, Matrix.star_eq_conjTranspose]
    _ = v ⬝ᵥ star v := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ha, Matrix.vecMul_one, dotProduct_comm]

/-- Extend the relative logarithm using the Euclidean norm of the inverse image
of the isotropic column. -/
def harrisRankOneCompactLogWeight (hr : 0 < r) (g : G) : ℝ :=
  Real.log ‖(toLp 2 (harrisIsotropicColumn hr) : V₂)‖ -
    Real.log ‖inverseColumn hr g‖ - Real.log |(ν g : ℝ)| / 2

theorem continuous_harrisRankOneCompactLogWeight (hr : 0 < r) :
    Continuous (harrisRankOneCompactLogWeight (d := d) hr) := by
  have hν : Continuous (fun g : G => (ν g : ℝ)) :=
    Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)
  exact (continuous_const.sub ((continuous_inverseColumn hr).norm.log
    fun g => norm_ne_zero_iff.mpr (inverseColumn_ne_zero hr g))).sub
      ((hν.abs.log fun g => abs_ne_zero.mpr (Units.ne_zero (ν g))).div_const 2)

theorem harrisRankOneCompactLogWeight_mul_left (hr : 0 < r) (p : P hr) (g : G) :
    harrisRankOneCompactLogWeight hr ((p : G) * g) =
      harrisIsotropicLineLogModulus hr p + harrisRankOneCompactLogWeight hr g := by
  simp only [harrisRankOneCompactLogWeight, harrisIsotropicLineLogModulus, inverseColumn_mul,
    map_inv, Units.val_inv_eq_inv_val, norm_smul, norm_inv, map_mul, Units.val_mul, abs_mul]
  rw [Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr
      (Units.ne_zero (harrisIsotropicLineCharacter hr p))))
      (norm_ne_zero_iff.mpr (inverseColumn_ne_zero hr g)),
    Real.log_inv, Real.log_mul (abs_ne_zero.mpr (Units.ne_zero (ν (p : G))))
      (abs_ne_zero.mpr (Units.ne_zero (ν g)))]
  ring

theorem harrisRankOneCompactLogWeight_mul_right (hr : 0 < r) (g k : G) (hk : k ∈ K) :
    harrisRankOneCompactLogWeight hr (g * k) = harrisRankOneCompactLogWeight hr g := by
  have hkν := ((mem_harrisCompactPart_iff k).mp hk).2
  have he : ‖inverseColumn hr (g * k)‖ = ‖inverseColumn hr g‖ := by
    unfold inverseColumn
    rw [_root_.mul_inv_rev, map_mul, ← Matrix.mulVec_mulVec]
    exact norm_toLp_mulVec_of_star_mul _ (chartMatrix_star_mul_of_compact k⁻¹ ((K).inv_mem hk)) _
  simp [harrisRankOneCompactLogWeight, he, hkν]

@[simp] theorem harrisRankOneCompactLogWeight_one (hr : 0 < r) :
    harrisRankOneCompactLogWeight hr (1 : G) = 0 := by
  simp [harrisRankOneCompactLogWeight, inverseColumn, Matrix.one_mulVec]

theorem harrisRankOneCompactLogWeight_on_stabilizer (hr : 0 < r) (p : P hr) :
    harrisRankOneCompactLogWeight hr (p : G) = harrisIsotropicLineLogModulus hr p := by
  simpa only [mul_one, harrisRankOneCompactLogWeight_one, add_zero] using
    harrisRankOneCompactLogWeight_mul_left hr p (1 : G)

theorem harrisRankOneCompactLogWeight_on_compact (hr : 0 < r) (k : G) (hk : k ∈ K) :
    harrisRankOneCompactLogWeight hr k = 0 := by
  simpa only [one_mul, harrisRankOneCompactLogWeight_one] using
    harrisRankOneCompactLogWeight_mul_right hr (1 : G) k hk

/-- The weight for right translation before exponentiating in the complex parameter. -/
def harrisRankOneCompactLogCocycle (hr : 0 < r) (x g : G) : ℝ :=
  harrisRankOneCompactLogWeight hr (x * g) - harrisRankOneCompactLogWeight hr x

theorem continuous_harrisRankOneCompactLogCocycle (hr : 0 < r) :
    Continuous (fun x : G × G => harrisRankOneCompactLogCocycle hr x.1 x.2) :=
  ((continuous_harrisRankOneCompactLogWeight hr).comp (continuous_fst.mul continuous_snd)).sub
    ((continuous_harrisRankOneCompactLogWeight hr).comp continuous_fst)

theorem harrisRankOneCompactLogCocycle_mul (hr : 0 < r) (x g h : G) :
    harrisRankOneCompactLogCocycle hr x (g * h) =
      harrisRankOneCompactLogCocycle hr x g + harrisRankOneCompactLogCocycle hr (x * g) h := by
  simp only [harrisRankOneCompactLogCocycle, mul_assoc]
  ring

theorem harrisRankOneCompactLogCocycle_mul_left (hr : 0 < r) (p : P hr) (x g : G) :
    harrisRankOneCompactLogCocycle hr ((p : G) * x) g =
      harrisRankOneCompactLogCocycle hr x g := by
  simp only [harrisRankOneCompactLogCocycle, mul_assoc, harrisRankOneCompactLogWeight_mul_left]
  ring

/-- The extension of the relative logarithm is continuous, covariant under left
multiplication by the line stabilizer, and invariant under right multiplication by
the compact part. Its translation differences give a continuous additive cocycle. -/
def HarrisRankOneCompactWeightStatement (hr : 0 < r) : Prop :=
  Continuous (harrisRankOneCompactLogWeight (d := d) hr) ∧
    (∀ (p : P hr) (g : G), harrisRankOneCompactLogWeight hr ((p : G) * g) =
      harrisIsotropicLineLogModulus hr p + harrisRankOneCompactLogWeight hr g) ∧
    (∀ (g k : G), k ∈ K → harrisRankOneCompactLogWeight hr (g * k) =
      harrisRankOneCompactLogWeight hr g) ∧
    Continuous (fun x : G × G => harrisRankOneCompactLogCocycle hr x.1 x.2) ∧
    (∀ x g h : G, harrisRankOneCompactLogCocycle hr x (g * h) =
      harrisRankOneCompactLogCocycle hr x g + harrisRankOneCompactLogCocycle hr (x * g) h) ∧
    (∀ (p : P hr) (x g : G), harrisRankOneCompactLogCocycle hr ((p : G) * x) g =
      harrisRankOneCompactLogCocycle hr x g)

theorem harrisRankOneCompactWeightProperties (hr : 0 < r) :
    HarrisRankOneCompactWeightStatement (d := d) hr :=
  ⟨continuous_harrisRankOneCompactLogWeight hr, harrisRankOneCompactLogWeight_mul_left hr,
    harrisRankOneCompactLogWeight_mul_right hr, continuous_harrisRankOneCompactLogCocycle hr,
    harrisRankOneCompactLogCocycle_mul hr, harrisRankOneCompactLogCocycle_mul_left hr⟩

end Langlands.Shimura
