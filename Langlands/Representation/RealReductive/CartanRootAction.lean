import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.CartanRootMultiplicity

/-! # The adjoint action on a Cartan root space -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- The determinant root character gives the scalar adjoint action on a root line. -/
theorem complexAdjoint_eq_cartanRootCharacter_smul (h𝔥 : R.IsThetaStableCartan 𝔥)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) (g : R.cartanSubgroup 𝔥)
    {Z : R.complexLieAlgebra} (hZ : Z ∈ R.cartanRootSpace 𝔥 α) :
    R.complexAdjoint ((g : R.zeroGroup) : G) Z = (R.cartanRootCharacter 𝔥 α g : ℂ) • Z := by
  have hdim := R.finrank_cartanRootSpace_eq_one h𝔥 hα
  obtain ⟨c, hc, _⟩ :=
    LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim (R.cartanRootAction 𝔥 α g)
  have hdet : (R.cartanRootCharacter 𝔥 α g : ℂ) = c := by
    change LinearMap.det (R.cartanRootAction 𝔥 α g) = c
    rw [hc, LinearMap.det_smul, hdim, pow_one, LinearMap.det_id, mul_one]
  rw [hdet]
  exact congrArg Subtype.val (LinearMap.congr_fun hc ⟨Z, hZ⟩)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Exponentiation on `𝔥 ∩ ⁰𝔤`, viewed as a homomorphism into the Cartan subgroup of `⁰G`. -/
def cartanExponential (h𝔥 : R.IsThetaStableCartan 𝔥) :
    Multiplicative ↥(𝔥.toSubmodule ⊓ R.lieZeroGroup) →* R.cartanSubgroup 𝔥 where
  toFun X := by
    refine ⟨⟨R.exp (X.toAdd : R.lieAlgebra),
      (R.mem_lieZeroGroup_iff_exp _).mp X.toAdd.property.2⟩, R.mem_cartanSubgroup.mpr ?_⟩
    intro Z hZ
    apply (R.adjoint_eq_self_iff_commute _ Z).mpr
    rw [R.coe_toUnits_exp]
    exact (R.commute_of_mem_thetaStableCartan h𝔥 X.toAdd.property.1 hZ).exp_left
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact R.exp_zero
  map_mul' X Y := by
    apply Subtype.ext
    apply Subtype.ext
    change R.exp ((X.toAdd : R.lieAlgebra) + (Y.toAdd : R.lieAlgebra)) =
      R.exp (X.toAdd : R.lieAlgebra) * R.exp (Y.toAdd : R.lieAlgebra)
    exact R.exp_add_of_commute
      (R.commute_of_mem_thetaStableCartan h𝔥 X.toAdd.property.1 Y.toAdd.property.1)

@[simp]
theorem coe_cartanExponential (h𝔥 : R.IsThetaStableCartan 𝔥)
    (X : Multiplicative ↥(𝔥.toSubmodule ⊓ R.lieZeroGroup)) :
    ((cartanExponential h𝔥 X : R.zeroGroup) : G) = R.exp (X.toAdd : R.lieAlgebra) := rfl

/-- Every Cartan exponential lies in the identity component of the Cartan subgroup. -/
theorem cartanExponential_mem_connectedComponentOfOne (h𝔥 : R.IsThetaStableCartan 𝔥)
    (X : Multiplicative ↥(𝔥.toSubmodule ⊓ R.lieZeroGroup)) :
    cartanExponential h𝔥 X ∈ Subgroup.connectedComponentOfOne (R.cartanSubgroup 𝔥) := by
  let f (t : ℝ) := cartanExponential h𝔥 (Multiplicative.ofAdd (t • X.toAdd))
  have : ContinuousSMul ℝ A := IsModuleTopology.toContinuousSMul ℝ A
  have hs : Continuous fun t : ℝ => t • (X.toAdd : R.lieAlgebra) :=
    (continuous_id.smul continuous_const).subtype_mk _
  have hf : Continuous f := ((R.continuous_exp.comp hs).subtype_mk _).subtype_mk _
  have h1 : (1 : R.cartanSubgroup 𝔥) ∈ Set.range f := ⟨0, by
    change cartanExponential h𝔥 (Multiplicative.ofAdd ((0 : ℝ) • X.toAdd)) = 1
    rw [zero_smul, ofAdd_zero, map_one]⟩
  exact (isPreconnected_range hf).subset_connectedComponent h1
    ⟨1, by simp only [f, one_smul, ofAdd_toAdd]⟩

private theorem hasDerivAt_dual_complexAdjoint_exp_smul (X : R.lieAlgebra)
    (Z : R.complexLieAlgebra) (φ : Module.Dual ℂ R.complexLieAlgebra) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (R.complexAdjoint (R.exp (s • X)) Z))
      (φ ⁅(1 : ℂ) ⊗ₜ[ℝ] X, R.complexAdjoint (R.exp (t • X)) Z⁆) t := by
  obtain ⟨U, V, rfl⟩ := R.exists_eq_one_tmul_add_I_tmul Z
  let ψ : R.lieAlgebra →L[ℝ] ℂ :=
    ((φ.restrictScalars ℝ) ∘ₗ TensorProduct.mk ℝ ℂ R.lieAlgebra 1).toContinuousLinearMap
  have hparts (x y : R.lieAlgebra) :
      φ ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) = ψ x + Complex.I * ψ y := by
    rw [show Complex.I ⊗ₜ[ℝ] y = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] y) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_add, map_smul, smul_eq_mul]
    rfl
  have hU := ψ.hasFDerivAt.comp_hasDerivAt t (R.hasDerivAt_adjoint_exp_smul_apply X U t)
  have hV := ψ.hasFDerivAt.comp_hasDerivAt t (R.hasDerivAt_adjoint_exp_smul_apply X V t)
  simpa only [map_add, R.complexAdjoint_tmul, hparts, LieRing.lie_add,
    LieAlgebra.ExtendScalars.bracket_tmul, one_mul] using! hU.add (hV.const_mul Complex.I)

/-- The adjoint of the Cartan exponential acts on a weight space by the exponential of its weight. -/
theorem complexAdjoint_exp_eq_weight_smul {α : 𝔥 →ₗ[ℝ] ℂ} (Y : 𝔥)
    {Z : R.complexLieAlgebra} (hZ : Z ∈ R.cartanRootSpace 𝔥 α) :
    R.complexAdjoint (R.exp Y) Z = Complex.exp (α Y) • Z := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let f (t : ℝ) := φ (R.complexAdjoint (R.exp (t • (Y : R.lieAlgebra))) Z)
  let a : ℂ := α Y
  have hfix (t : ℝ) : R.adjoint (R.exp (t • (Y : R.lieAlgebra))) Y = Y := by
    apply (R.adjoint_eq_self_iff_commute _ _).mpr
    rw [R.coe_toUnits_exp, SetLike.val_smul]
    exact ((Commute.refl (Y : A)).smul_left t).exp_left
  have hf (t : ℝ) : HasDerivAt f (a * f t) t := by
    have h := hasDerivAt_dual_complexAdjoint_exp_smul (Y : R.lieAlgebra) Z φ t
    have hfix_complex : R.complexAdjoint (R.exp (t • (Y : R.lieAlgebra)))
        ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) = (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra) := by
      rw [R.complexAdjoint_tmul, hfix]
    have hbracket : ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra),
        R.complexAdjoint (R.exp (t • (Y : R.lieAlgebra))) Z⁆ =
          a • R.complexAdjoint (R.exp (t • (Y : R.lieAlgebra))) Z := by
      rw [← hfix_complex, ← LieEquiv.map_lie, (R.mem_cartanRootSpace 𝔥).1 hZ Y, map_smul]
    simpa only [hbracket, map_smul, smul_eq_mul] using h
  let v (t : ℝ) := Complex.exp ((t : ℂ) * -a) * f t
  have hv (t : ℝ) : HasDerivAt v 0 t := by
    have hx : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * -a))
        (Complex.exp ((t : ℂ) * -a) * -a) t := by
      simpa only [id_eq, Complex.ofReal_one, one_mul] using
        ((hasDerivAt_id t).ofReal_comp.mul_const (-a)).cexp
    have hzero : Complex.exp ((t : ℂ) * -a) * -a * f t +
        Complex.exp ((t : ℂ) * -a) * (a * f t) = 0 := by ring
    simpa only [hzero] using! hx.mul (hf t)
  have he := is_const_of_deriv_eq_zero (fun t => (hv t).differentiableAt)
    (fun t => (hv t).deriv) 1 0
  have he' : (Complex.exp a)⁻¹ * φ (R.complexAdjoint (R.exp Y) Z) = φ Z := by
    simpa only [v, f, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul,
      one_smul, zero_smul, R.exp_zero, map_one, one_apply_eq_self, Complex.exp_zero,
      Complex.exp_neg] using he
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
  rw [← he', ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]

/-- The root character of a Cartan element represented by an exponential is `exp (α Y)`. -/
theorem cartanRootCharacter_eq_exp_of_coe_eq_exp (h𝔥 : R.IsThetaStableCartan 𝔥)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) (Y : 𝔥) (g : R.cartanSubgroup 𝔥)
    (hg : ((g : R.zeroGroup) : G) = R.exp Y) :
    (R.cartanRootCharacter 𝔥 α g : ℂ) = Complex.exp (α Y) := by
  obtain ⟨Z, hZ, hZ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  have h := complexAdjoint_eq_cartanRootCharacter_smul h𝔥 hα g hZ
  rw [hg, complexAdjoint_exp_eq_weight_smul Y hZ] at h
  exact ((smul_left_injective ℂ hZ₀) h).symm

end Langlands.RealReductive.RealReductiveGroup
