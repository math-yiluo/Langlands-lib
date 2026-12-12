import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.CasimirMultiplier
import Langlands.Representation.RealReductive.ExpLeftDerivative

/-! # The radial derivative in Cartan coordinates -/

noncomputable section

open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup Langlands.Shimura

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : ChartedSpace R.compactLieAlgebra R.maximalCompact := R.compactChartedSpace

private def cartanCoordinates :
    Diffeomorph (𝓘(ℝ, R.compactLieAlgebra).prod 𝓘(ℝ, R.pSpace)) 𝓘(ℝ, R.lieAlgebra)
      (R.maximalCompact × R.pSpace) G ∞ :=
  (cartanDecomposition A G R).2.choose

private theorem cartanCoordinates_apply (q : R.maximalCompact × R.pSpace) :
    R.cartanCoordinates q = R.cartanMap q :=
  congrFun (cartanDecomposition A G R).2.choose_spec q

/-- The unique Lie algebra coordinate `X ∈ 𝔭` in `g = k exp X`. -/
def cartanPFactor (g : G) : R.pSpace := (R.cartanCoordinates.symm g).2

@[simp] theorem cartanPFactor_cartanMap (q : R.maximalCompact × R.pSpace) :
    R.cartanPFactor (R.cartanMap q) = q.2 := by
  rw [← R.cartanCoordinates_apply]
  exact congrArg Prod.snd (R.cartanCoordinates.symm_apply_apply q)

theorem contMDiff_cartanPFactor :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.pSpace) ∞ R.cartanPFactor :=
  contMDiff_snd.comp R.cartanCoordinates.symm.contMDiff

local notation "valG" => fun g : G => ((R.toUnits g : Aˣ) : A)

private theorem exp_two_smul_cartanPFactor (g : G) :
    valG (R.exp ((2 : ℝ) • (R.cartanPFactor g : R.lieAlgebra))) =
      R.dagger (valG g) * valG g := by
  obtain ⟨⟨k, X⟩, hg⟩ := R.cartanCoordinates.surjective g
  change R.cartanCoordinates (k, X) = g at hg
  rw [← hg, R.cartanCoordinates_apply, R.cartanPFactor_cartanMap]
  let x := ((X : R.lieAlgebra) : A)
  let a := valG (k : G)
  have hX : R.dagger x = x := R.mem_pSpace.mp X.property
  have hk : R.dagger a * a = 1 :=
    (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.property
  simp only [R.cartanMap_apply, map_mul, Units.val_mul, R.coe_toUnits_exp, SetLike.val_smul]
  change NormedSpace.exp ((2 : ℝ) • x) =
    R.dagger (a * NormedSpace.exp x) * (a * NormedSpace.exp x)
  rw [R.dagger.apply_mul, involution_apply_exp, hX, two_smul ℝ,
    exp_add_of_commute' (Commute.refl x)]
  symm
  calc
    _ = NormedSpace.exp x * (R.dagger a * a) * NormedSpace.exp x := by simp only [mul_assoc]
    _ = _ := by rw [hk, mul_one]

private theorem two_smul_cartan_projection (Y : R.lieAlgebra) :
    (2 : ℝ) • (Submodule.projectionOnto _ _ R.isCompl_realKAlgebra_pSpace.symm Y :
      R.lieAlgebra) = Y + R.daggerLie Y := by
  let k := Submodule.projectionOnto _ _ R.isCompl_realKAlgebra_pSpace Y
  let p := Submodule.projectionOnto _ _ R.isCompl_realKAlgebra_pSpace.symm Y
  have hY : (k : R.lieAlgebra) + (p : R.lieAlgebra) = Y :=
    Submodule.projection_add_projection_eq_self R.isCompl_realKAlgebra_pSpace Y
  have hk : R.daggerLie (k : R.lieAlgebra) = -(k : R.lieAlgebra) :=
    Subtype.ext (R.mem_realKAlgebra.mp k.property)
  have hp : R.daggerLie (p : R.lieAlgebra) = (p : R.lieAlgebra) :=
    Subtype.ext (R.mem_pSpace.mp p.property)
  change (2 : ℝ) • (p : R.lieAlgebra) = _
  rw [← hY, map_add, hk, hp, two_smul]
  abel

variable {R} (B : R.CasimirForm)

/-- The square of the radius in `R.cartanTube`, evaluated in the unique Cartan coordinates. -/
def CasimirForm.cartanRadiusSq (g : G) : ℝ := B.form (R.cartanPFactor g) (R.cartanPFactor g)

theorem CasimirForm.cartanRadiusSq_nonneg (g : G) : 0 ≤ B.cartanRadiusSq g := by
  rcases eq_or_ne (R.cartanPFactor g : R.lieAlgebra) 0 with h | h
  · simp [cartanRadiusSq, h]
  · exact (B.pos_of_mem_pSpace _ (R.cartanPFactor g).property h).le

theorem CasimirForm.mem_cartanTube_iff (g : G) (r : ℝ) :
    g ∈ R.cartanTube B r ↔ B.cartanRadiusSq g ≤ r ^ 2 := by
  constructor
  · rintro ⟨k, hk, X, hX, hle, rfl⟩
    change B.cartanRadiusSq (R.cartanMap (⟨k, hk⟩, ⟨X, hX⟩)) ≤ r ^ 2
    simpa only [cartanRadiusSq, R.cartanPFactor_cartanMap] using hle
  · obtain ⟨⟨k, X⟩, hg⟩ := R.cartanCoordinates.surjective g
    change R.cartanCoordinates (k, X) = g at hg
    rw [← hg, R.cartanCoordinates_apply]
    intro h
    refine ⟨k, k.property, X, X.property, ?_, rfl⟩
    simpa only [cartanRadiusSq, R.cartanPFactor_cartanMap] using h

theorem CasimirForm.contMDiff_cartanRadiusSq :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℝ) ∞ B.cartanRadiusSq := by
  have hX := R.pSpace.subtypeL.contDiff.contMDiff.comp R.contMDiff_cartanPFactor
  exact B.form.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.comp_contMDiff
    (hX.prodMk_space hX)

/-- The derivative of the squared Cartan radius along the left invariant direction `Y`. -/
theorem CasimirForm.hasDerivAt_cartanRadiusSq_mul_exp (g : G) (Y : R.lieAlgebra) :
    HasDerivAt (fun t : ℝ => B.cartanRadiusSq (g * R.exp (t • Y)))
      (2 * B.form (R.cartanPFactor g)
        (Submodule.projectionOnto _ _ R.isCompl_realKAlgebra_pSpace.symm Y)) 0 := by
  let γ (t : ℝ) := g * R.exp (t • Y)
  let X (t : ℝ) : R.lieAlgebra := R.cartanPFactor (γ t)
  let := R.rangeChartedSpace
  let := R.lieGroup ∞
  have he : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp :=
    (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R.lieAlgebra) ∞ γ :=
    contMDiff_const.mul (he.comp (contDiff_id.smul contDiff_const).contMDiff)
  have hX : ContDiff ℝ ∞ X :=
    (R.pSpace.subtypeL.contDiff.contMDiff.comp (R.contMDiff_cartanPFactor.comp hγ)).contDiff
  let V := deriv X 0
  have hV : HasDerivAt X V 0 := (hX.differentiable (by simp)).differentiableAt.hasDerivAt
  have hzero : γ 0 = g := by simp [γ]
  let a := R.toUnits g
  let c := R.exp ((2 : ℝ) • X 0)
  let b := R.toUnits c
  let U := R.expLeftDerivative ((2 : ℝ) • X 0) ((2 : ℝ) • V)
  have ha : HasDerivAt (fun t => valG (γ t)) ((a : A) * (Y : A)) 0 := by
    simpa only [γ, map_mul, Units.val_mul, a] using (R.hasDerivAt_toUnits_exp_smul Y).const_mul (a : A)
  have hb : (b : A) = R.dagger (a : A) * a := by
    simpa only [b, c, X, hzero, a] using R.exp_two_smul_cartanPFactor (γ 0)
  have heq : (fun t => valG (R.exp ((2 : ℝ) • X t))) =
      fun t => R.dagger (valG (γ t)) * valG (γ t) :=
    funext fun t => R.exp_two_smul_cartanPFactor (γ t)
  have hVX : HasDerivAt (fun t => (2 : ℝ) • X t) ((2 : ℝ) • V) 0 := hV.const_smul (2 : ℝ)
  have hleft : HasDerivAt (fun t => valG (R.exp ((2 : ℝ) • X t))) ((b : A) * (U : A)) 0 := by
    have h := (R.hasFDerivAt_toUnits_exp ((2 : ℝ) • X 0)).comp_hasDerivAt 0 hVX
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      Submodule.subtypeL_apply, b, c, U] using h
  rw [heq] at hleft
  have hright := (R.dagger.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 ha).fun_mul ha
  have hvel : (b : A) * (U : A) =
      R.dagger ((a : A) * (Y : A)) * (a : A) + R.dagger (a : A) * ((a : A) * (Y : A)) := by
    simpa only [Function.comp_def, hzero, a, LinearMap.coe_toContinuousLinearMap'] using
      hleft.unique hright
  have hU : U = R.adjoint c⁻¹ (R.daggerLie Y) + Y := by
    apply Subtype.ext
    apply b.mul_right_inj.mp
    change (b : A) * (U : A) = (b : A) * ((R.adjoint c⁻¹ (R.daggerLie Y) : A) + Y)
    rw [hvel, R.coe_adjoint_apply, map_inv, inv_inv, R.coe_daggerLie, mul_add, R.dagger.apply_mul]
    change (R.dagger (Y : A) * R.dagger (a : A)) * (a : A) +
        R.dagger (a : A) * ((a : A) * (Y : A)) =
      (b : A) * ((↑b⁻¹ : A) * R.dagger (Y : A) * (b : A)) + (b : A) * (Y : A)
    rw [mul_assoc (R.dagger (Y : A)), ← mul_assoc (R.dagger (a : A)), ← hb,
      ← mul_assoc (b : A) _ (b : A), ← mul_assoc (b : A) (↑b⁻¹ : A), Units.mul_inv, one_mul]
  have hF := R.form_expLeftDerivative B.form B.adjoint_invariant ((2 : ℝ) • X 0) ((2 : ℝ) • V)
  have hF' : B.form (X 0) U = B.form (X 0) ((2 : ℝ) • V) := by
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hF
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hF
  have had := B.adjoint_invariant c⁻¹ (X 0) (R.daggerLie Y)
  rw [show R.adjoint c⁻¹ (X 0) = X 0 from R.adjoint_exp_smul_inv_self 2 (X 0)] at had
  have hpair : B.form (X 0) ((2 : ℝ) • V) =
      B.form (X 0) ((2 : ℝ) • (Submodule.projectionOnto _ _
        R.isCompl_realKAlgebra_pSpace.symm Y : R.lieAlgebra)) := by
    rw [← hF', hU, map_add, had, R.two_smul_cartan_projection, map_add, add_comm]
  have hdiff := ContinuousLinearMap.hasDerivAt_of_bilinear (B := B.form.toContinuousBilinearMap)
    (fun _ => hV) (fun _ => hV)
  simp only [LinearMap.toContinuousBilinearMap_apply] at hdiff
  rw [B.isSymm.eq V (X 0), ← two_mul, ← smul_eq_mul, ← map_smul, hpair, map_smul,
    smul_eq_mul] at hdiff
  simpa only [X, hzero, γ, cartanRadiusSq] using hdiff

end Langlands.RealReductive.RealReductiveGroup
