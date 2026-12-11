import Langlands.Analysis.ContinuousCharacterReal
import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.CartanRootCharacterExponential
import Langlands.Representation.RealReductive.CartanSubgroupExponential
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement

/-! # The exponential and character differentials of the Cartan ρ-cover -/

set_option autoImplicit false

noncomputable section

open Langlands.LinearLieGroup
open scoped TensorProduct

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

open private cartanZeroInclusion zeroGroupUnitsEquiv_cartanZeroExp
  continuous_cartanZeroExpToSubgroup cartanZeroExpToSubgroup_add
  from Langlands.Representation.RealReductive.CartanSubgroupExponential

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- In the ambient algebra, the zero Cartan inclusion is the original inclusion. -/
theorem cartanInclusion_cartanZeroToCartan (Y : R.cartanZeroLieAlgebra 𝔥) :
    R.cartanInclusion 𝔥 (R.cartanZeroToCartan 𝔥 Y) = (Y : 𝔸) := by
  let e := LinearEquiv.ofInjective (R.cartanInclusion 𝔥) (R.cartanInclusion_injective 𝔥)
  exact congrArg Subtype.val (e.apply_symm_apply (Submodule.inclusion inf_le_left Y))

private theorem coe_cartanZeroExpToSubgroup (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsCartanSubalgebra 𝔥) (Y : R.cartanZeroLieAlgebra 𝔥) :
    ((R.cartanZeroExpToSubgroup hR h𝔥 Y : R.zeroGroup) : G) =
      R.exp (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) := by
  apply R.toUnits_injective
  apply Units.ext
  change (((R.zeroGroupUnitsEquiv (R.cartanZeroExp 𝔥 Y)).val : 𝔸ˣ) : 𝔸) = _
  rw [zeroGroupUnitsEquiv_cartanZeroExp, IsExpLieAlgebra.coe_expG, R.coe_toUnits_exp]
  exact congrArg NormedSpace.exp (cartanInclusion_cartanZeroToCartan Y).symm

private theorem cartanZeroExpToSubgroup_zero (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsCartanSubalgebra 𝔥) :
    R.cartanZeroExpToSubgroup hR h𝔥 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change ((R.cartanZeroExpToSubgroup hR h𝔥 0 : R.zeroGroup) : G) = 1
  rw [coe_cartanZeroExpToSubgroup, map_zero]
  simp

private theorem hasDerivAt_exp_smul_zero (a : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp (t • a)) a 0 := by
  simpa only [id_eq, zero_smul, Complex.exp_zero, one_smul, one_mul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const a).cexp

private theorem rhoSquareCharacter_cartanZeroExp_of_cartanRoots (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α) (Y : R.cartanZeroLieAlgebra 𝔥) :
    (R.rhoSquareCharacter 𝔥 Φ (R.cartanZeroExpToSubgroup hR h𝔥.1 Y) : ℂ) =
      Complex.exp (2 * R.rhoFunctional 𝔥 Φ (R.cartanZeroToCartan 𝔥 Y)) := by
  rw [rhoSquareCharacter, MonoidHom.finsetProd_apply, Units.coe_prod]
  rw [Finset.prod_congr rfl fun α hα => R.cartanRootCharacter_cartanZeroExp hR h𝔥 (hΦ α hα) Y,
    ← Complex.exp_sum]
  congr 1
  simp only [rhoFunctional, LinearMap.smul_apply, LinearMap.sum_apply, Complex.real_smul]
  push_cast
  ring

/-- The Cartan exponential lifts by taking the second coordinate to be `exp ρ(Y)`. -/
def rhoCoverExpOfRoots (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α)
    (Y : R.cartanZeroLieAlgebra 𝔥) : R.rhoCover 𝔥 Φ :=
  ⟨(R.cartanZeroExpToSubgroup hR h𝔥.1 Y,
    Units.mk0 _ (Complex.exp_ne_zero (R.rhoFunctional 𝔥 Φ (R.cartanZeroToCartan 𝔥 Y)))), by
    apply (R.mem_rhoCover 𝔥).mpr
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, rhoSquareCharacter_cartanZeroExp_of_cartanRoots hR h𝔥 hΦ]
    rw [Units.val_mk0, pow_two, ← Complex.exp_add, two_mul]⟩

/-- The base of the cover exponential is the group exponential. -/
theorem coe_rhoCoverExpOfRoots_base (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    ((rhoCoverExpOfRoots hR h𝔥 hΦ Y).val.1 : G) = R.exp (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) :=
  coe_cartanZeroExpToSubgroup hR h𝔥.1 Y

private def rhoCoverInclusion {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (z : R.rhoCover 𝔥 Φ) : R.zeroGroup × ℂ :=
  ((z.val.1 : R.zeroGroup), (z.val.2 : ℂ))

private theorem rhoCoverExtend_inclusion {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (F : R.rhoCover 𝔥 Φ → ℂ) (z : R.rhoCover 𝔥 Φ) :
    R.rhoCoverExtend 𝔥 Φ F (rhoCoverInclusion z) = F z := by
  classical
  have hj : Function.Injective (rhoCoverInclusion (R := R) (𝔥 := 𝔥) (Φ := Φ)) := by
    intro x y heq
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst heq))
      (Units.ext (congrArg Prod.snd heq)))
  change (if h : ∃ x, rhoCoverInclusion x = rhoCoverInclusion z then F h.choose else 0) = _
  split
  · rename_i h
    rw [hj h.choose_spec]
  · rename_i h
    exact (h ⟨z, rfl⟩).elim

private theorem rhoCoverExpOfRoots_zero (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α) :
    rhoCoverExpOfRoots hR h𝔥 hΦ 0 = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · exact cartanZeroExpToSubgroup_zero hR h𝔥.1
  · apply Units.ext
    change Complex.exp (R.rhoFunctional 𝔥 Φ (R.cartanZeroToCartan 𝔥 0)) = 1
    simp

private theorem rhoCoverExpOfRoots_add (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α)
    (X Y : R.cartanZeroLieAlgebra 𝔥) :
    rhoCoverExpOfRoots hR h𝔥 hΦ (X + Y) = rhoCoverExpOfRoots hR h𝔥 hΦ X * rhoCoverExpOfRoots hR h𝔥 hΦ Y := by
  apply Subtype.ext
  apply Prod.ext
  · exact cartanZeroExpToSubgroup_add R hR h𝔥.1 X Y
  · apply Units.ext
    change Complex.exp (R.rhoFunctional 𝔥 Φ (R.cartanZeroToCartan 𝔥 (X + Y))) =
      Complex.exp (R.rhoFunctional 𝔥 Φ (R.cartanZeroToCartan 𝔥 X)) *
        Complex.exp (R.rhoFunctional 𝔥 Φ (R.cartanZeroToCartan 𝔥 Y))
    rw [map_add, map_add, Complex.exp_add]

private theorem continuous_rhoCoverExpOfRoots (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α) :
    Continuous (rhoCoverExpOfRoots hR h𝔥 hΦ) := by
  apply Continuous.subtype_mk
  apply (continuous_cartanZeroExpToSubgroup R hR h𝔥.1).prodMk
  let l := (R.rhoFunctional 𝔥 Φ).comp (R.cartanZeroToCartan 𝔥)
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  exact Complex.continuous_exp.comp l.toContinuousLinearMap.continuous

/-- A continuous multiplicative character of a real topological vector space has a
real-linear exponent. -/
theorem exists_linearMap_exp_of_continuous_map_add
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    {f : E → ℂ} (hfcont : Continuous f) (hf₀ : f 0 = 1)
    (hfadd : ∀ X Y, f (X + Y) = f X * f Y) :
    ∃ l : E →ₗ[ℝ] ℂ, ∀ Y, f Y = Complex.exp (l Y) := by
  have hex (Y : E) : ∃ a : ℂ, ∀ t : ℝ, f (t • Y) = Complex.exp (t • a) := by
    obtain ⟨a, ha⟩ := ContinuousCharacterReal.exists_eq_exp (φ := fun t => f (t • Y))
      (hfcont.comp (continuous_id.smul continuous_const)) (by simp only [zero_smul, hf₀])
      (fun s t => by simp only [add_smul, hfadd])
    exact ⟨a, fun t => by rw [ha, Complex.real_smul, mul_comm]⟩
  choose a ha using hex
  have hd (Y : E) : HasDerivAt (fun t : ℝ => f (t • Y)) (a Y) 0 := by
    rw [funext (ha Y)]
    exact hasDerivAt_exp_smul_zero _
  let l : E →ₗ[ℝ] ℂ :=
    { toFun := a
      map_add' := fun X Y => by
        have h (t : ℝ) : f (t • (X + Y)) = Complex.exp (t • (a X + a Y)) := by
          rw [smul_add, hfadd, ha, ha, smul_add, Complex.exp_add]
        apply (hd (X + Y)).unique
        rw [funext h]
        exact hasDerivAt_exp_smul_zero _
      map_smul' := fun c Y => by
        have h (t : ℝ) : f (t • (c • Y)) = Complex.exp (t • (c • a Y)) := by
          rw [smul_smul, ha, smul_smul]
        apply (hd (c • Y)).unique
        rw [funext h]
        exact hasDerivAt_exp_smul_zero _ }
  exact ⟨l, fun Y => by
    change f Y = Complex.exp (a Y)
    simpa only [one_smul] using ha Y 1⟩

/-- Every continuous character of the ρ-cover has a differential on the Cartan. -/
theorem exists_isRhoCoverDifferential_of_cartanRoots (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α)
    {η : R.rhoCover 𝔥 Φ →* ℂˣ} (hη : Continuous η) :
    ∃ lam : 𝔥 →ₗ[ℝ] ℂ, R.IsRhoCoverDifferential 𝔥 Φ η lam := by
  classical
  let E := rhoCoverExpOfRoots hR h𝔥 hΦ
  let f (Y : R.cartanZeroLieAlgebra 𝔥) : ℂ := η (E Y)
  have hfcont : Continuous f := Units.continuous_val.comp (hη.comp (continuous_rhoCoverExpOfRoots hR h𝔥 hΦ))
  have hf₀ : f 0 = 1 := by simp [f, E, rhoCoverExpOfRoots_zero]
  have hfadd (X Y : R.cartanZeroLieAlgebra 𝔥) : f (X + Y) = f X * f Y := by
    simp [f, E, rhoCoverExpOfRoots_add]
  obtain ⟨l, hl⟩ := exists_linearMap_exp_of_continuous_map_add hfcont hf₀ hfadd
  have hj : Function.Injective (R.cartanZeroToCartan 𝔥) := by
    intro X Y h
    apply Subtype.ext
    simpa only [cartanInclusion_cartanZeroToCartan] using congrArg (R.cartanInclusion 𝔥) h
  obtain ⟨p, hp⟩ := (R.cartanZeroToCartan 𝔥).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  refine ⟨l.comp p, fun x Y => ?_⟩
  have hval : f Y = Complex.exp ((l.comp p) (R.cartanZeroToCartan 𝔥 Y)) := by
    have h := LinearMap.congr_fun hp Y
    change p (R.cartanZeroToCartan 𝔥 Y) = Y at h
    simpa only [LinearMap.comp_apply, h] using hl Y
  change R.rhoCoverExtend 𝔥 Φ (fun z => (η z : ℂ)) (rhoCoverInclusion (x * E Y)) = _
  rw [rhoCoverExtend_inclusion, map_mul, Units.val_mul]
  exact congrArg ((η x : ℂ) * ·) hval

/-- A character on a lifted exponential is the exponential of its differential. -/
theorem coe_character_rhoCoverExp_of_isRhoCoverDifferential (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α) {η : R.rhoCover 𝔥 Φ →* ℂˣ}
    {lam : 𝔥 →ₗ[ℝ] ℂ} (hlam : R.IsRhoCoverDifferential 𝔥 Φ η lam)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    (η (rhoCoverExpOfRoots hR h𝔥 hΦ Y) : ℂ) = Complex.exp (lam (R.cartanZeroToCartan 𝔥 Y)) := by
  let E := rhoCoverExpOfRoots hR h𝔥 hΦ
  have h := hlam 1 Y
  change R.rhoCoverExtend 𝔥 Φ (fun z => (η z : ℂ)) (rhoCoverInclusion (1 * E Y)) = _ at h
  rw [one_mul, rhoCoverExtend_inclusion, map_one, Units.val_one, one_mul] at h
  exact h

/-- The differential of a unitary character is purely imaginary on the Lie algebra
of the ρ-cover. -/
theorem re_eq_zero_of_isRhoCoverDifferential (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α) {η : R.rhoCover 𝔥 Φ →* ℂˣ}
    (hη : ∀ x, ‖(η x : ℂ)‖ = 1) {lam : 𝔥 →ₗ[ℝ] ℂ}
    (hlam : R.IsRhoCoverDifferential 𝔥 Φ η lam) (Y : R.cartanZeroLieAlgebra 𝔥) :
    (lam (R.cartanZeroToCartan 𝔥 Y)).re = 0 := by
  have hn := congrArg norm
    (coe_character_rhoCoverExp_of_isRhoCoverDifferential hR h𝔥 hΦ hlam Y)
  rw [hη, Complex.norm_exp] at hn
  exact (Real.exp_eq_one_iff (x := _)).mp hn.symm

end Langlands.RealReductive.RealReductiveGroup
