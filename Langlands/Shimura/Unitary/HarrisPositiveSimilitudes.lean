import Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting
import Mathlib.Algebra.Ring.Subring.Units

/-! # The positive-multiplier Harris real group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

variable (n : ℕ) (I : Type*) [DecidableEq I] (d : I)

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "Gℝ" => HarrisRealGroup n I d
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "ν" => AlgebraInvolution.multiplier σ
local notation "j" => AlgebraInvolution.unitaryInclusion σ
local notation "Rpos" => Units.posSubgroup ℝ
local notation "rν" => harrisAbsMultiplierRoot n I d
local notation "s" => harrisSplitCentralScalar n I d

/-- The subgroup of the real Harris group whose multiplier is positive. -/
def harrisPositiveSimilitudeGroup : Subgroup Gℝ :=
  (Rpos).comap ν

local notation "G⁺" => harrisPositiveSimilitudeGroup n I d

/-- The real scalar similitude homomorphism is continuous in the matrix topology. -/
theorem continuous_harrisSplitCentralScalar : Continuous (s) := by
  have h : Continuous (algebraMap ℝ M) := continuous_algebraMap ℝ M
  exact (h.units_map.prodMk (continuous_id.pow 2)).subtype_mk _

/-- The positive square-root character is continuous. -/
theorem continuous_harrisAbsMultiplierRoot : Continuous (rν) := by
  have cm : Continuous (ν) := continuous_snd.comp continuous_subtype_val
  have cv : Continuous fun g : Gℝ => (rν g).val :=
    Real.continuous_sqrt.comp (continuous_abs.comp (Units.continuous_val.comp cm))
  exact Units.continuous_iff.mpr ⟨cv, by
    change Continuous fun g : Gℝ => ((rν g)⁻¹ : ℝˣ).val
    simpa only [Function.comp_def, map_inv] using cv.comp continuous_inv⟩

private theorem harrisPositiveSimilitude_root_sq (g : G⁺) :
    (rν g.val) ^ 2 = ν g.val := by
  apply Units.ext
  have hpos : 0 < (ν g.val : ℝˣ).val := g.property
  change (√|(ν g.val : ℝˣ).val|) ^ 2 = (ν g.val : ℝˣ).val
  rw [abs_of_pos hpos, Real.sq_sqrt hpos.le]

private def harrisPositiveSimilitudeNormalize (g : G⁺) : (MonoidHom.ker ν) :=
  ⟨(s (rν g.val))⁻¹ * g.val, by
    change ν ((s (rν g.val))⁻¹ * g.val) = 1
    rw [map_mul, map_inv, harrisSplitCentralScalar_multiplier,
      harrisPositiveSimilitude_root_sq, inv_mul_cancel]⟩

private def harrisPositiveSimilitudeCoordinates (g : G⁺) : Rpos × G¹ :=
  (⟨rν g.val, Real.sqrt_pos.mpr (abs_pos.mpr (Units.ne_zero (ν g.val)))⟩,
    (σ).unitaryEquivKernel.symm (harrisPositiveSimilitudeNormalize n I d g))

private theorem continuous_harrisPositiveSimilitudeCoordinates :
    Continuous (harrisPositiveSimilitudeCoordinates n I d) := by
  have hr : Continuous fun g : G⁺ => rν g.val :=
    (continuous_harrisAbsMultiplierRoot n I d).comp continuous_subtype_val
  have hs : Continuous fun g : G⁺ => (s (rν g.val))⁻¹ * g.val :=
    ((continuous_harrisSplitCentralScalar n I d).comp hr).inv.mul continuous_subtype_val
  have hm : Continuous fun g : G⁺ => ((s (rν g.val))⁻¹ * g.val).val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp hs)
  exact (hr.subtype_mk _).prodMk (hm.subtype_mk _)

private theorem harrisPositiveSimilitude_mul (r a : ℝˣ) (u v : G¹) :
    s (r * a) * j (u * v) = (s r * j u) * (s a * j v) := by
  rw [map_mul, map_mul]
  have h : Commute (s a) (j u) := harrisSplitCentralScalar_commute n I d a (j u)
  exact h.mul_mul_mul_comm (s r) (j v)

/-- The positive-multiplier group is the topological product of its positive real scalars and
its norm-one group. -/
def harrisPositiveSimilitudeEquiv : (Rpos × G¹) ≃ₜ* G⁺ where
  toFun p := ⟨s p.1.val * j p.2, by
    change (0 : ℝ) < (ν (s p.1.val * j p.2) : ℝˣ).val
    have h : ν (j p.2) = 1 := rfl
    rw [map_mul, h, mul_one, harrisSplitCentralScalar_multiplier, Units.val_pow_eq_pow_val]
    exact pow_pos p.1.property _⟩
  invFun := harrisPositiveSimilitudeCoordinates n I d
  left_inv p := by
    have hroot : rν (s p.1.val * j p.2) = p.1.val := by
      apply Units.ext
      have h : ν (j p.2) = 1 := rfl
      have hpos : (0 : ℝ) < p.1.val.val := p.1.property
      change √|(ν (s p.1.val * j p.2) : ℝˣ).val| = p.1.val.val
      rw [map_mul, h, mul_one, harrisSplitCentralScalar_multiplier, Units.val_pow_eq_pow_val,
        abs_of_pos (pow_pos hpos _), Real.sqrt_sq hpos.le]
    apply Prod.ext
    · exact Subtype.ext hroot
    · apply (σ).unitaryEquivKernel.injective
      change (σ).unitaryEquivKernel ((σ).unitaryEquivKernel.symm _) = _
      rw [MulEquiv.apply_symm_apply]
      apply Subtype.ext
      change (s (rν (s p.1.val * j p.2)))⁻¹ * (s p.1.val * j p.2) = j p.2
      rw [hroot, inv_mul_cancel_left]
  right_inv g := by
    apply Subtype.ext
    have h : j ((σ).unitaryEquivKernel.symm (harrisPositiveSimilitudeNormalize n I d g)) =
        (s (rν g.val))⁻¹ * g.val :=
      congrArg Subtype.val ((σ).unitaryEquivKernel.apply_symm_apply
        (harrisPositiveSimilitudeNormalize n I d g))
    change s (rν g.val) * j ((σ).unitaryEquivKernel.symm
      (harrisPositiveSimilitudeNormalize n I d g)) = g.val
    rw [h, mul_inv_cancel_left]
  map_mul' p q := by
    apply Subtype.ext
    change s (p.1.val * q.1.val) * j (p.2 * q.2) =
      (s p.1.val * j p.2) * (s q.1.val * j q.2)
    exact harrisPositiveSimilitude_mul n I d p.1.val q.1.val p.2 q.2
  continuous_toFun := by
    have hs : Continuous fun p : Rpos × G¹ => s p.1.val :=
      (continuous_harrisSplitCentralScalar n I d).comp (continuous_subtype_val.comp continuous_fst)
    have hj : Continuous (j) := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    have he : Continuous fun p : Rpos × G¹ => s p.1.val * j p.2 :=
      hs.mul (hj.comp continuous_snd)
    exact he.subtype_mk _
  continuous_invFun := continuous_harrisPositiveSimilitudeCoordinates n I d

@[simp]
theorem harrisPositiveSimilitudeEquiv_apply (r : Rpos) (u : G¹) :
    (harrisPositiveSimilitudeEquiv n I d (r, u)).val = s r.val * j u :=
  rfl

end Langlands.Shimura
