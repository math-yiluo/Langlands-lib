import Langlands.Shimura.Unitary.SimilitudeArchimedean
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Algebra.Group.Commute.Units

/-! # Unitary correction of small changes of basis -/

noncomputable section

open Filter
open scoped Topology ContDiff

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] (σ : AlgebraInvolution ℝ A)

private theorem eventually_unitSquareRoot (g : Aˣ) :
    ∀ᶠ h in 𝓝 (1 : Aˣ), σ.units h = h → Commute h g →
      ∃ s : Aˣ, s * s = h ∧ σ.units s = s ∧ Commute s g := by
  let e := (LinearEquiv.smulOfNeZero (K := ℝ) (M := A) (2 : ℝ) (by norm_num)).toContinuousLinearEquiv
  let f : A → A := fun x => x * x
  have hf : ContDiffAt ℝ 1 f 1 := contDiff_id.contDiffAt.mul contDiff_id.contDiffAt
  have hd : HasFDerivAt f (e : A →L[ℝ] A) 1 := by
    refine ((hasFDerivAt_id (1 : A)).mul' (hasFDerivAt_id (1 : A))).congr_fderiv ?_
    ext y
    change 1 * y + y * 1 = (2 : ℝ) • y
    rw [one_mul, mul_one, two_smul]
  let S := hf.toOpenPartialHomeomorph f hd (by simp)
  have h1S : (1 : A) ∈ S.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hS1 : S (1 : A) = 1 := one_mul 1
  have h1T : (1 : A) ∈ S.target := hS1 ▸ S.map_source h1S
  have hS1' : S.symm (1 : A) = 1 := by
    have h := S.left_inv h1S
    rwa [hS1] at h
  let q : Aˣ → A := fun h => S.symm h.val
  have hq : ContinuousAt q (1 : Aˣ) :=
    (S.continuousAt_symm h1T).comp_of_eq Units.continuous_val.continuousAt Units.val_one
  have hq1 : q 1 = 1 := hS1'
  have hs : ContinuousAt (fun h => σ (q h)) (1 : Aˣ) :=
    σ.linear.continuous_of_finiteDimensional.continuousAt.comp hq
  have hs1 : σ (q 1) = 1 := by rw [hq1, σ.apply_one]
  let a : A → A := fun z => g.val * z * (g⁻¹ : Aˣ).val
  have ha : Continuous a := (continuous_const.mul continuous_id).mul continuous_const
  have ha1 : a (q 1) = 1 := by
    rw [hq1]
    change g.val * 1 * (g⁻¹ : Aˣ).val = 1
    rw [mul_one, g.mul_inv]
  filter_upwards [
    Units.continuous_val.continuousAt.eventually_mem (S.open_target.mem_nhds h1T),
    hq.eventually_mem (S.open_source.mem_nhds (hq1.symm ▸ h1S)),
    hs.eventually_mem (S.open_source.mem_nhds (hs1.symm ▸ h1S)),
    (ha.continuousAt.comp hq).eventually_mem (S.open_source.mem_nhds (by rw [Function.comp_apply, ha1]; exact h1S))]
      with h hh hqS hsS haS hself hcomm
  have hhq : q h * q h = h.val := S.right_inv hh
  have hqU : IsUnit (q h) := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (by
    rw [pow_two, hhq]
    exact h.isUnit)
  refine ⟨hqU.unit, Units.ext ?_, Units.ext ?_, Units.ext ?_⟩
  · simpa only [Units.val_mul, IsUnit.unit_spec] using hhq
  · simp only [units_val, IsUnit.unit_spec]
    apply S.injOn hsS hqS
    change σ (q h) * σ (q h) = q h * q h
    rw [← σ.apply_mul, hhq, ← units_val, hself]
  · simp only [Units.val_mul, IsUnit.unit_spec]
    have he : a (q h) = q h := by
      apply S.injOn haS hqS
      change a (q h) * a (q h) = q h * q h
      have hm (x y : A) : a x * a y = a (x * y) := by
        simp only [a, mul_assoc, g.inv_mul_cancel_left]
      rw [hm, hhq]
      have hgh : (g : A) * (h : A) = (h : A) * (g : A) := by
        simpa only [Units.val_mul] using congrArg Units.val hcomm.symm.eq
      change (g : A) * (h : A) * (g⁻¹ : Aˣ).val = (h : A)
      rw [hgh, g.mul_inv_cancel_right]
    simpa only [a, Units.inv_mul_cancel_right] using (congrArg (· * g.val) he).symm

/-- In a sufficiently small neighborhood of the identity, any conjugation
between two points with the same similitude multiplier can be effected by
a unitary element of the algebra. -/
theorem eventually_exists_unitary_conjugator (x : Aˣ) (c : ℝˣ)
    (hx : x * σ.units x = scalarUnits c) :
    ∀ᶠ u in 𝓝 (1 : Aˣ), ∀ y : Aˣ, y * σ.units y = scalarUnits c →
      u * x = y * u → ∃ k : σ.unitary, k.val * x = y * k.val := by
  let p : Aˣ → Aˣ := fun u => σ.units u * u
  have hs : Continuous σ.units := by
    rw [Units.continuous_iff]
    exact ⟨σ.linear.continuous_of_finiteDimensional.comp Units.continuous_val,
      σ.linear.continuous_of_finiteDimensional.comp Units.continuous_coe_inv⟩
  have hp : Continuous p := hs.mul continuous_id
  have hp₁ : p 1 = 1 := by simp [p]
  have hp0 : Tendsto p (𝓝 (1 : Aˣ)) (𝓝 1) := by
    have h := hp.tendsto (1 : Aˣ)
    rwa [hp₁] at h
  have hnear := hp0.eventually (eventually_unitSquareRoot σ x)
  filter_upwards [hnear] with u hu y hy hxy
  have hself : σ.units (p u) = p u := by simp [p]
  have hsxy : σ.units u * y = x * σ.units u := by
    have hu' := congrArg σ.units hxy
    simp only [units_mul] at hu'
    have hx' : σ.units x = x⁻¹ * scalarUnits c := by rw [← hx, inv_mul_cancel_left]
    have hy' : σ.units y = y⁻¹ * scalarUnits c := by rw [← hy, inv_mul_cancel_left]
    simp only [hx', hy', mul_assoc, (scalarUnits_commute c (σ.units u)).eq] at hu'
    rw [← mul_assoc, ← mul_assoc] at hu'
    have he : SemiconjBy (σ.units u) y⁻¹ x⁻¹ := (mul_right_cancel hu').symm
    exact (SemiconjBy.inv_right_iff.mp he).eq
  have hc : Commute (p u) x := by
    show σ.units u * u * x = x * (σ.units u * u)
    rw [mul_assoc, hxy, ← mul_assoc, hsxy, mul_assoc]
  obtain ⟨s, he, hσs, hsx⟩ := hu hself hc
  let k := u * s⁻¹
  have hk : σ.units k * k = 1 := by
    change σ.units (u * s⁻¹) * (u * s⁻¹) = 1
    rw [units_mul, units_inv, hσs]
    calc
      _ = s⁻¹ * ((σ.units u * u) * s⁻¹) := by simp only [mul_assoc]
      _ = 1 := by
        rw [show σ.units u * u = s * s from he.symm, mul_inv_cancel_right, inv_mul_cancel]
  refine ⟨⟨k, ?_⟩, ?_⟩
  · apply (σ.mem_unitary_iff k).mpr
    exact congrArg Units.val (by rw [show σ.units k = k⁻¹ from eq_inv_of_mul_eq_one_left hk,
      mul_inv_cancel] : k * σ.units k = 1)
  · change u * s⁻¹ * x = y * (u * s⁻¹)
    rw [mul_assoc, hsx.inv_left.eq, ← mul_assoc, hxy, mul_assoc]

end Langlands.Shimura.AlgebraInvolution
