import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

/-!
# Left-translated differential of the group exponential

An adjoint-invariant bilinear form pairs the differential of the exponential
at `Z`, translated back to the identity, with `Z` as it pairs the input
direction with `Z`.
-/

noncomputable section

open Filter Function NormedSpace
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸

local notation "valG" => fun g : G => ((R.toUnits g : 𝔸ˣ) : 𝔸)

/-- The differential of `R.exp` at `Z`, expressed at the identity by left translation. -/
def expLeftDerivative (Z : R.lieAlgebra) : R.lieAlgebra →L[ℝ] R.lieAlgebra :=
  fderiv ℝ (R.expTransition Z) Z

theorem hasFDerivAt_toUnits_exp (Z : R.lieAlgebra) :
    HasFDerivAt (fun Y => valG (R.exp Y))
      ((ContinuousLinearMap.mul ℝ 𝔸 (valG (R.exp Z))).comp
        (R.lieAlgebra.toSubmodule.subtypeL.comp (R.expLeftDerivative Z))) Z := by
  have hΘ : HasFDerivAt (R.expTransition Z) (R.expLeftDerivative Z) Z :=
    ((R.contDiffAt_expTransition Z).differentiableAt (by simp)).hasFDerivAt
  let θ (Y : R.lieAlgebra) : 𝔸 := R.expTransition Z Y
  have hθ : HasFDerivAt θ
      (R.lieAlgebra.toSubmodule.subtypeL.comp (R.expLeftDerivative Z)) Z :=
    R.lieAlgebra.toSubmodule.subtypeL.hasFDerivAt.comp Z hΘ
  have hθ₀ : θ Z = 0 := by simp [θ, R.expTransition_self]
  have he : HasFDerivAt (fun Y => NormedSpace.exp (θ Y))
      (R.lieAlgebra.toSubmodule.subtypeL.comp (R.expLeftDerivative Z)) Z := by
    have h₀ : HasFDerivAt NormedSpace.exp (1 : 𝔸 →L[ℝ] 𝔸) (θ Z) :=
      hθ₀.symm ▸ hasFDerivAt_exp_zero
    exact (h₀.comp Z hθ).congr_fderiv (by ext Y; rfl)
  apply ((ContinuousLinearMap.mul ℝ 𝔸 (valG (R.exp Z))).hasFDerivAt.comp Z he).congr_of_eventuallyEq
  have hnear : ∀ᶠ Y : R.lieAlgebra in 𝓝 Z,
      NormedSpace.exp (-(Z : 𝔸)) * NormedSpace.exp (Y : 𝔸) ∈ R.isExpLieAlgebra.nhdOne := by
    have hopen := R.isExpLieAlgebra.isOpen_nhdOne.preimage
      (continuous_const.mul ((contDiff_exp (n := 0) 𝔸).continuous.comp continuous_subtype_val)
        : Continuous (fun Y : R.lieAlgebra => NormedSpace.exp (-(Z : 𝔸)) * NormedSpace.exp (Y : 𝔸)))
    apply hopen.mem_nhds
    change NormedSpace.exp (-(Z : 𝔸)) * NormedSpace.exp (Z : 𝔸) ∈ R.isExpLieAlgebra.nhdOne
    rw [← exp_add_of_commute' (Commute.refl (Z : 𝔸)).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
    exact R.isExpLieAlgebra.one_mem_nhdOne
  filter_upwards [hnear] with Y hY
  change valG (R.exp Y) = valG (R.exp Z) * NormedSpace.exp (θ Y)
  simp only [R.exp_eq_mul_exp_expTransition hY, map_mul, Units.val_mul, R.coe_toUnits_exp, θ]

theorem hasDerivAt_toUnits_exp_add_smul (Z Y : R.lieAlgebra) :
    HasDerivAt (fun t : ℝ => valG (R.exp (Z + t • Y)))
      (valG (R.exp Z) * (R.expLeftDerivative Z Y : 𝔸)) 0 := by
  let L := (1 : ℝ →L[ℝ] ℝ).smulRight Y
  have h : HasDerivAt (fun t : ℝ => Z + t • Y) Y 0 := by
    simpa only [L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, zero_add]
      using (hasDerivAt_const (0 : ℝ) Z).fun_add
        (L.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have he : HasFDerivAt (fun W => valG (R.exp W))
      ((ContinuousLinearMap.mul ℝ 𝔸 (valG (R.exp Z))).comp
        (R.lieAlgebra.toSubmodule.subtypeL.comp (R.expLeftDerivative Z))) (Z + (0 : ℝ) • Y) := by
    simpa only [zero_smul, add_zero] using R.hasFDerivAt_toUnits_exp Z
  exact he.comp_hasDerivAt 0 h

@[simp] theorem expLeftDerivative_zero :
    R.expLeftDerivative 0 = ContinuousLinearMap.id ℝ R.lieAlgebra := by
  apply ContinuousLinearMap.ext
  intro Y
  apply Subtype.ext
  simpa only [zero_add, R.exp_zero, map_one, Units.val_one, one_mul, ContinuousLinearMap.id_apply] using
    (R.hasDerivAt_toUnits_exp_add_smul 0 Y).unique
      (show HasDerivAt (fun t : ℝ => valG (R.exp (0 + t • Y))) (Y : 𝔸) 0 by
        simpa only [zero_add] using R.hasDerivAt_toUnits_exp_smul Y)

theorem adjoint_exp_smul_inv_self (c : ℝ) (Z : R.lieAlgebra) :
    R.adjoint (R.exp (c • Z))⁻¹ Z = Z := by
  apply Subtype.ext
  rw [R.coe_adjoint_apply, map_inv, inv_inv]
  have hcomm : Commute (Z : 𝔸) (valG (R.exp (c • Z))) := by
    change Commute (Z : 𝔸) (↑(R.toUnits (R.exp (c • Z))) : 𝔸)
    rw [R.coe_toUnits_exp, SetLike.val_smul]
    exact ((Commute.refl (Z : 𝔸)).smul_right c).exp_right
  rw [mul_assoc, hcomm.eq, ← mul_assoc, Units.inv_mul, one_mul]

private theorem expLeftDerivative_double (Z Y : R.lieAlgebra) :
    (2 : ℝ) • R.expLeftDerivative ((2 : ℝ) • Z) Y =
      R.adjoint (R.exp Z)⁻¹ (R.expLeftDerivative Z Y) + R.expLeftDerivative Z Y := by
  let a := R.toUnits (R.exp Z)
  let u : 𝔸 := R.expLeftDerivative Z Y
  have hdouble (t : ℝ) : valG (R.exp ((2 : ℝ) • Z + t • ((2 : ℝ) • Y))) =
      valG (R.exp (Z + t • Y)) * valG (R.exp (Z + t • Y)) := by
    have harg : (2 : ℝ) • Z + t • ((2 : ℝ) • Y) = ((1 : ℝ) + 1) • (Z + t • Y) := by
      rw [one_add_one_eq_two, smul_add, smul_comm t (2 : ℝ)]
    simp only [harg, R.exp_add_smul, one_smul, map_mul, Units.val_mul]
  have ha₀ : (↑(R.toUnits (R.exp ((2 : ℝ) • Z))) : 𝔸) = (a : 𝔸) * a := by
    simpa only [zero_smul, add_zero, a] using hdouble 0
  have h' := R.hasDerivAt_toUnits_exp_add_smul ((2 : ℝ) • Z) ((2 : ℝ) • Y)
  simp_rw [hdouble] at h'
  rw [ha₀, map_smul, SetLike.val_smul] at h'
  have h := (R.hasDerivAt_toUnits_exp_add_smul Z Y).fun_mul
    (R.hasDerivAt_toUnits_exp_add_smul Z Y)
  have hvel : (a : 𝔸) * a * ((2 : ℝ) • (R.expLeftDerivative ((2 : ℝ) • Z) Y : 𝔸)) =
      ((a : 𝔸) * u) * a + (a : 𝔸) * ((a : 𝔸) * u) := by
    simpa only [zero_smul, add_zero, a, u] using h'.unique h
  apply Subtype.ext
  apply ((a * a).mul_right_inj).mp
  change (a : 𝔸) * a * ((2 : ℝ) • (R.expLeftDerivative ((2 : ℝ) • Z) Y : 𝔸)) =
    (a : 𝔸) * a * ((R.adjoint (R.exp Z)⁻¹ (R.expLeftDerivative Z Y) : 𝔸) + u)
  rw [hvel, R.coe_adjoint_apply, map_inv, inv_inv, mul_add]
  change (a : 𝔸) * u * a + (a : 𝔸) * (a * u) =
    (a : 𝔸) * a * ((↑a⁻¹ : 𝔸) * u * a) + (a : 𝔸) * a * u
  rw [← mul_assoc _ _ u, ← mul_assoc _ _ (a : 𝔸), ← mul_assoc _ _ u,
    mul_assoc (a : 𝔸) (a : 𝔸) (↑a⁻¹ : 𝔸), Units.mul_inv, mul_one]

/-- Pairing the left-translated exponential derivative with its base direction in an
adjoint-invariant bilinear form gives the pairing with the original input direction. -/
theorem form_expLeftDerivative (F : LinearMap.BilinForm ℝ R.lieAlgebra)
    (hF : ∀ (g : G) (X Y : R.lieAlgebra), F (R.adjoint g X) (R.adjoint g Y) = F X Y)
    (Z Y : R.lieAlgebra) :
    F Z (R.expLeftDerivative Z Y) = F Z Y := by
  let f (s : ℝ) := F Z (R.expLeftDerivative (s • Z) Y)
  have hdouble (s : ℝ) : f (2 * s) = f s := by
    have h := congrArg (F Z) (R.expLeftDerivative_double (s • Z) Y)
    have had := hF (R.exp (s • Z))⁻¹ Z (R.expLeftDerivative (s • Z) Y)
    rw [R.adjoint_exp_smul_inv_self] at had
    rw [map_smul, map_add, had, smul_smul, smul_eq_mul] at h
    exact (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)) (h.trans (two_mul _).symm)
  have hseq (n : ℕ) : f ((1 / 2 : ℝ) ^ n) = f 1 := by
    induction n with
    | zero => simp only [pow_zero]
    | succ n ih =>
      rw [← hdouble, show 2 * (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n by
        rw [pow_succ]; ring, ih]
  have hcont : ContinuousAt (fun X => F Z (R.expLeftDerivative X Y)) 0 :=
    (F Z).toContinuousLinearMap.continuous.continuousAt.comp
      ((R.contDiffAt_fderiv_expTransition 0).continuousAt.clm_apply continuousAt_const)
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow' : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n • Z) atTop (𝓝 0) := by
    simpa only [zero_smul] using hpow.smul_const Z
  have hlim : Tendsto (fun n : ℕ => f ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (F Z Y)) := by
    simpa only [Function.comp_def, f, expLeftDerivative_zero, ContinuousLinearMap.id_apply] using
      hcont.tendsto.comp hpow'
  have hconst : Tendsto (fun n : ℕ => f ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (f 1)) := by
    simpa only [hseq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => f 1) atTop (𝓝 (f 1)))
  simpa only [f, one_smul] using tendsto_nhds_unique hconst hlim

end Langlands.RealReductive.RealReductiveGroup
