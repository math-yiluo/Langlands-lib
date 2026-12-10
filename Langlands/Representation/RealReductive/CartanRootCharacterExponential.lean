import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CartanSubgroupExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The root characters on Cartan exponentials -/

noncomputable section

open Langlands.LinearLieGroup
open scoped TensorProduct

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

open private zeroRangeEquiv zeroExpStructure from Langlands.Representation.RealReductive.Schwartz
open private continuous_cartanZeroExpToSubgroup cartanZeroExpToSubgroup_add from
  Langlands.Representation.RealReductive.CartanSubgroupExponential

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem hasDerivAt_apply_complexAdjoint_exp
    (φ : R.complexLieAlgebra →ₗ[ℂ] ℂ) (Y : R.lieAlgebra) (X : R.complexLieAlgebra) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (R.complexAdjoint (R.exp (s • Y)) X))
      (φ ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, R.complexAdjoint (R.exp (t • Y)) X⁆) t := by
  obtain ⟨U, V, rfl⟩ := R.exists_eq_one_tmul_add_I_tmul X
  let ψ : R.lieAlgebra →L[ℝ] ℂ :=
    ((φ.restrictScalars ℝ) ∘ₗ (TensorProduct.mk ℝ ℂ R.lieAlgebra 1)).toContinuousLinearMap
  have hI (W : R.lieAlgebra) : Complex.I ⊗ₜ[ℝ] W = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] W) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hf (g : G) : φ (R.complexAdjoint g ((1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V)) =
      ψ (R.adjoint g U) + Complex.I * ψ (R.adjoint g V) := by
    rw [map_add, complexAdjoint_tmul, complexAdjoint_tmul, map_add, hI, map_smul, smul_eq_mul]
    rfl
  have hd (g : G) :
      φ ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, R.complexAdjoint g ((1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V)⁆ =
        ψ ⁅Y, R.adjoint g U⁆ + Complex.I * ψ ⁅Y, R.adjoint g V⁆ := by
    let Yc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] Y
    rw [map_add, complexAdjoint_tmul, complexAdjoint_tmul, lie_add Yc,
      LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul, one_mul, map_add, hI, map_smul, smul_eq_mul]
    rfl
  simp_rw [hf, hd]
  exact (ψ.hasFDerivAt.comp_hasDerivAt t (R.hasDerivAt_adjoint_exp_smul_apply Y U t)).add
    ((ψ.hasFDerivAt.comp_hasDerivAt t (R.hasDerivAt_adjoint_exp_smul_apply Y V t)).const_mul
      Complex.I)

/-- On root vectors, the adjoint of the exponential acts by the exponential of the root. -/
theorem complexAdjoint_exp_apply_of_mem_cartanRootSpace
    {α : h →ₗ[ℝ] ℂ} {X : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace h α) (Y : h) :
    R.complexAdjoint (R.exp (Y : R.lieAlgebra)) X = Complex.exp (α Y) • X := by
  apply (Module.bijective_dual_eval ℂ R.complexLieAlgebra).injective
  apply LinearMap.ext
  intro φ
  let a := α Y
  let f (t : ℝ) := φ (R.complexAdjoint (R.exp (t • (Y : R.lieAlgebra))) X)
  have hcomm (t : ℝ) :
      R.complexAdjoint (R.exp (t • (Y : R.lieAlgebra))) ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) =
        (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra) := by
    rw [complexAdjoint_tmul]
    congr 1
    apply Subtype.ext
    rw [R.coe_adjoint_apply, ← map_inv, ← R.exp_neg, R.coe_toUnits_exp, R.coe_toUnits_exp]
    change NormedSpace.exp (t • (Y : A)) * (Y : A) * NormedSpace.exp (-(t • (Y : A))) = (Y : A)
    let := NormedAlgebra.restrictScalars ℚ ℝ A
    rw [((Commute.refl (Y : A)).smul_left t).exp_left.eq, mul_assoc,
      ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, NormedSpace.exp_zero, mul_one]
  have hf (t : ℝ) : HasDerivAt f (a * f t) t := by
    have hd := R.hasDerivAt_apply_complexAdjoint_exp φ (Y : R.lieAlgebra) X t
    rw [← hcomm t, ← LieEquiv.map_lie,
      (mem_cartanRootSpace (R := R) (𝔥 := h)).mp hX Y, map_smul, map_smul] at hd
    exact hd
  let v (t : ℝ) := Complex.exp (t • -a) * f t
  have hv (t : ℝ) : HasDerivAt v 0 t := by
    have he : HasDerivAt (fun s : ℝ => Complex.exp (s • -a))
        (Complex.exp (t • -a) * -a) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (-a)).cexp
    have hd := he.fun_mul (hf t)
    have hder : Complex.exp (t • -a) * -a * f t + Complex.exp (t • -a) * (a * f t) = 0 := by
      ring
    rwa [hder] at hd
  have h0 : R.exp (0 : R.lieAlgebra) = 1 := by
    apply R.toUnits_injective
    apply Units.ext
    simp
  have hc := is_const_of_deriv_eq_zero (fun t => (hv t).differentiableAt)
    (fun t => (hv t).deriv) 1 0
  have hv1 : Complex.exp (-a) * f 1 = φ X := by
    simpa [v, f, h0] using hc
  change φ (R.complexAdjoint (R.exp (Y : R.lieAlgebra)) X) = φ (Complex.exp a • X)
  calc
    _ = f 1 := by simp [f]
    _ = _ := by
      rw [map_smul, smul_eq_mul, ← hv1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, one_mul]

private theorem coe_cartanZeroExp_eq_exp (Y : R.cartanZeroLieAlgebra h) :
    (R.cartanZeroExp h Y : G) = R.exp (R.cartanZeroToCartan h Y : R.lieAlgebra) := by
  have hY : R.cartanInclusion h (R.cartanZeroToCartan h Y) = (Y : A) :=
    congrArg Subtype.val
      ((LinearEquiv.ofInjective (R.cartanInclusion h) (R.cartanInclusion_injective h)).apply_symm_apply
        ⟨(Y : A), (Submodule.mem_inf.mp Y.2).1⟩)
  apply R.toUnits_injective
  apply Units.ext
  change (((zeroRangeEquiv R) (R.cartanZeroExp h Y)).val : A) = _
  rw [cartanZeroExp, zeroGroupExp, ContinuousMulEquiv.apply_symm_apply,
    IsExpLieAlgebra.coe_expG, R.coe_toUnits_exp]
  exact congrArg NormedSpace.exp hY.symm

/-- A root character takes the value `exp(α(Y))` on the Cartan exponential of `Y`. -/
theorem cartanRootCharacter_cartanZeroExp (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan h) {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α)
    (Y : R.cartanZeroLieAlgebra h) :
    (R.cartanRootCharacter h α (R.cartanZeroExpToSubgroup hR hh.1 Y) : ℂ) =
      Complex.exp (α (R.cartanZeroToCartan h Y)) := by
  let d := Complex.exp (α (R.cartanZeroToCartan h Y))
  have he : R.cartanRootAction h α (R.cartanZeroExpToSubgroup hR hh.1 Y) =
      d • LinearMap.id := by
    ext X
    change R.complexAdjoint (R.cartanZeroExp h Y : G) (X : R.complexLieAlgebra) =
      d • (X : R.complexLieAlgebra)
    rw [R.coe_cartanZeroExp_eq_exp]
    exact R.complexAdjoint_exp_apply_of_mem_cartanRootSpace X.2 (R.cartanZeroToCartan h Y)
  change LinearMap.det (R.cartanRootAction h α (R.cartanZeroExpToSubgroup hR hh.1 Y)) = d
  rw [he, LinearMap.det_smul, R.finrank_cartanRootSpace_eq_one hh hα, pow_one,
    LinearMap.det_id, mul_one]

/-- The square character takes the value `exp(2ρ(Y))` on the Cartan exponential of `Y`. -/
theorem rhoSquareCharacter_cartanZeroExp (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P) (Y : R.cartanZeroLieAlgebra h) :
    (R.rhoSquareCharacter h P (R.cartanZeroExpToSubgroup hR hh.1 Y) : ℂ) =
      Complex.exp (2 * R.rhoFunctional h P (R.cartanZeroToCartan h Y)) := by
  simp only [rhoSquareCharacter, MonoidHom.finsetProd_apply, Units.coe_prod]
  calc
    _ = ∏ α ∈ P, Complex.exp (α (R.cartanZeroToCartan h Y)) := Finset.prod_congr rfl fun α hα =>
      R.cartanRootCharacter_cartanZeroExp hR hh ((hP.1 α).mpr (Or.inl hα)) Y
    _ = _ := by
      rw [← Complex.exp_sum]
      congr 1
      simp only [rhoFunctional, LinearMap.smul_apply, LinearMap.sum_apply, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_ofNat]
      field_simp

/-- The lift of the Cartan exponential to the ρ-cover through the identity. -/
def rhoCoverExp (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    (Y : R.cartanZeroLieAlgebra h) : R.rhoCover h P :=
  let z := Complex.exp (R.rhoFunctional h P (R.cartanZeroToCartan h Y))
  ⟨(R.cartanZeroExpToSubgroup hR hh.1 Y, Units.mk0 z (Complex.exp_ne_zero _)), by
    apply Units.ext
    change z ^ 2 = _
    rw [R.rhoSquareCharacter_cartanZeroExp hR hh hP, pow_two, two_mul, Complex.exp_add]⟩

theorem rhoCoverExp_add (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    (Y Z : R.cartanZeroLieAlgebra h) :
    R.rhoCoverExp hR hh hP (Y + Z) = R.rhoCoverExp hR hh hP Y * R.rhoCoverExp hR hh hP Z := by
  apply Subtype.ext
  exact Prod.ext (cartanZeroExpToSubgroup_add R hR hh.1 Y Z)
    (Units.ext (by simp [rhoCoverExp, map_add, Complex.exp_add]))

theorem continuous_rhoCoverExp (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P) :
    Continuous (R.rhoCoverExp hR hh hP) := by
  have hz : Continuous fun Y : R.cartanZeroLieAlgebra h =>
      (R.rhoCoverExp hR hh hP Y).val.2 := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    exact Complex.continuous_exp.comp
      ((R.rhoFunctional h P).comp (R.cartanZeroToCartan h)).continuous_of_finiteDimensional
  exact ((continuous_cartanZeroExpToSubgroup R hR hh.1).prodMk hz).subtype_mk _

end Langlands.RealReductive.RealReductiveGroup
