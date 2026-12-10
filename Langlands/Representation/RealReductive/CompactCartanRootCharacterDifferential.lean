import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.CompactCentreDerivedParameters
import Langlands.Representation.RealReductive.IdentityComponentDerivedCenter
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Differentials of determinant root characters on a compact Cartan -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- With a compact Cartan, the identity component is contained in the zero group. -/
theorem connectedComponentOfOne_le_zeroGroup_of_isCompactCartan (h𝔱 : R.IsCompactCartan 𝔱) :
    Subgroup.connectedComponentOfOne G ≤ R.zeroGroup :=
  R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
    (R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱)

/-- The compact Cartan subgroup maps into the Cartan subgroup of the zero group. -/
def compactCartanToCartan (h𝔱 : R.IsCompactCartan 𝔱) :
    R.compactCartanSubgroup 𝔱 →* R.cartanSubgroup 𝔱 where
  toFun b :=
    let hb := R.mem_compactCartanSubgroup.mp b.property
    ⟨⟨b, R.connectedComponentOfOne_le_zeroGroup_of_isCompactCartan h𝔱 hb.1⟩,
      R.mem_cartanSubgroup.mpr hb.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_compactCartanToCartan (h𝔱 : R.IsCompactCartan 𝔱) :
    Continuous (R.compactCartanToCartan h𝔱) :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem hasDerivAt_complexAdjoint_exp_apply (X : R.lieAlgebra) (Y : R.complexLieAlgebra)
    (φ : R.complexLieAlgebra →ₗ[ℂ] ℂ) (t : ℝ) :
    HasDerivAt (fun s => φ (R.complexAdjoint (R.exp (s • X)) Y))
      (φ ⁅(1 : ℂ) ⊗ₜ[ℝ] X, R.complexAdjoint (R.exp (t • X)) Y⁆) t := by
  induction Y using TensorProduct.inductionOn with
  | tmul a Z =>
    let f := (φ.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ R.lieAlgebra a)
    have h := f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (R.hasDerivAt_adjoint_exp_smul_apply X Z t)
    change HasDerivAt (fun s => φ (a ⊗ₜ[ℝ] (R.adjoint (R.exp (s • X)) Z)))
      (φ (a ⊗ₜ[ℝ] ⁅X, R.adjoint (R.exp (t • X)) Z⁆)) t at h
    simpa only [complexAdjoint_tmul, LieAlgebra.ExtendScalars.bracket_tmul, one_mul] using h
  | add Y Z hY hZ =>
    simpa only [map_add, LieRing.lie_add] using hY.fun_add hZ

/-- The complex group adjoint of an exponential scales an eigenvector of the Lie adjoint by the
exponential of its eigenvalue. -/
theorem complexAdjoint_exp_apply_of_lie_eq_smul {X : R.lieAlgebra}
    {Y : R.complexLieAlgebra} {z : ℂ}
    (hY : ⁅(1 : ℂ) ⊗ₜ[ℝ] X, Y⁆ = z • Y) :
    R.complexAdjoint (R.exp X) Y = Complex.exp z • Y := by
  have hfix (t : ℝ) : R.adjoint (R.exp (t • X)) X = X := by
    apply (R.adjoint_eq_self_iff_commute _ _).mpr
    rw [R.coe_toUnits_exp, SetLike.val_smul]
    exact ((Commute.refl (X : 𝔸)).smul_left t).exp_left
  let b := Module.finBasis ℂ R.complexLieAlgebra
  apply b.repr.injective
  ext i
  let φ := b.coord i
  change φ (R.complexAdjoint (R.exp X) Y) = φ (Complex.exp z • Y)
  let f (t : ℝ) := φ (R.complexAdjoint (R.exp (t • X)) Y)
  have hderiv (t : ℝ) : HasDerivAt f (z * f t) t := by
    have had := congrArg (R.complexAdjoint (R.exp (t • X))) hY
    simp only [map_smul, LieEquiv.map_lie, complexAdjoint_tmul, hfix] at had
    simpa only [f, had, map_smul, smul_eq_mul] using
      R.hasDerivAt_complexAdjoint_exp_apply X Y φ t
  let g (t : ℝ) := Complex.exp (-(t : ℂ) * z) * f t
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have hcast : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa only [id, Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
    have h := ((hcast.neg.mul_const z).cexp).mul (hderiv t)
    convert h using 1
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) 1 0
  have hc : Complex.exp (-z) * f 1 = φ Y := by
    simpa only [g, Complex.ofReal_one, neg_mul, one_mul, Complex.ofReal_zero, neg_zero,
      zero_mul, Complex.exp_zero, f, zero_smul, exp_zero, map_one, one_apply_eq_self] using h
  have hexp : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have heq := congrArg (Complex.exp z * ·) hc
  rw [← mul_assoc, hexp, one_mul] at heq
  simpa only [f, one_smul, map_smul, smul_eq_mul] using heq

/-- The determinant root character of a compact Cartan has differential equal to the weight
multiplied by the dimension of its root space. -/
theorem isAnalyticallyIntegral_finrank_smul (h𝔱 : R.IsCompactCartan 𝔱)
    (α : 𝔱 →ₗ[ℝ] ℂ) :
    R.IsAnalyticallyIntegral 𝔱 (Module.finrank ℂ (R.cartanRootSpace 𝔱 α) • α) := by
  refine ⟨(R.cartanRootCharacter 𝔱 α).comp (R.compactCartanToCartan h𝔱),
    (R.continuous_cartanRootCharacter 𝔱 α).comp (R.continuous_compactCartanToCartan h𝔱),
    ?_⟩
  intro X b hb
  let L := R.cartanRootAction 𝔱 α (R.compactCartanToCartan h𝔱 b)
  change LinearMap.det L = Complex.exp _
  have hL : L = Complex.exp (α X) • LinearMap.id := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    change R.complexAdjoint (b : G) (Y : R.complexLieAlgebra) =
      Complex.exp (α X) • (Y : R.complexLieAlgebra)
    rw [hb]
    exact R.complexAdjoint_exp_apply_of_lie_eq_smul ((R.mem_cartanRootSpace 𝔱).mp Y.property X)
  simp only [hL, LinearMap.det_smul, LinearMap.det_id, mul_one, LinearMap.smul_apply,
    nsmul_eq_mul, Complex.exp_nat_mul]

end Langlands.RealReductive.RealReductiveGroup
