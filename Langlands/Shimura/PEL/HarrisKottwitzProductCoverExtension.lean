import Langlands.Shimura.PEL.HarrisKottwitzScalarExponential

/-! # Extending bounded actions from the determinant-one product -/

noncomputable section

open LieAlgebra.SpecialLinear
open scoped BigOperators LieAlgebra.Pi

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [Fintype I] {d : I}

local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisDetOneProduct n d

/-- The product character on the scalar circles with the prescribed integer exponents. -/
def harrisScalarPowerCharacter (k : I → ℤ) : (I → Circle) →* ℂ where
  toFun z := ∏ i, (z i : ℂ) ^ k i
  map_one' := by simp
  map_mul' z z' := by
    simp only [Pi.mul_apply, Circle.coe_mul, mul_zpow, Finset.prod_mul_distrib]

@[simp] theorem harrisScalarPowerCharacter_apply (k : I → ℤ) (z : I → Circle) :
    harrisScalarPowerCharacter k z = ∏ i, (z i : ℂ) ^ k i := rfl

theorem continuous_harrisScalarPowerCharacter (k : I → ℤ) :
    Continuous (harrisScalarPowerCharacter k) :=
  continuous_finsetProd _ fun i _ =>
    ((continuous_zpow (k i)).comp ((continuous_apply i) : Continuous fun z : I → Circle => z i))
      |>.subtype_val

theorem norm_harrisScalarPowerCharacter (k : I → ℤ) (z : I → Circle) :
    ‖harrisScalarPowerCharacter k z‖ = 1 := by
  simp [norm_prod, norm_zpow]

variable [DecidableEq I] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A determinant-one action with the prescribed scalar-root values extends uniquely to the
Harris group with the given power character on the circles. -/
theorem existsUnique_extendHarrisDetOneProductAction (hn : 0 < n)
    (τ : S →* (V →L[ℂ] V)) (k : I → ℤ)
    (hroot : ∀ z (hz : ∀ i, z i ^ n = 1) (x : V),
      τ (harrisSignatureDetOneScalar n d z hz) x = harrisScalarPowerCharacter k z • x) :
    ∃! π : G →* (V →L[ℂ] V), harrisDetOneProductRestrict π = τ ∧
      ∀ z x, π (harrisSignatureCircleScalar n d z) x = harrisScalarPowerCharacter k z • x := by
  let c := harrisScalarPowerCharacter k
  let a := (algebraMap ℂ (V →L[ℂ] V)).toMonoidHom.comp c
  have ha (z : I → Circle) (x : V) : a z x = c z • x := by
    change (algebraMap ℂ (V →L[ℂ] V) (c z)) x = _
    rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  have hac (z : I → Circle) (s : S) : Commute (a z) (τ s) :=
    Algebra.commutes (c z) (τ s)
  have hr (z : I → Circle) (hz : ∀ i, z i ^ n = 1) :
      a z = τ (harrisSignatureDetOneScalar n d z hz) :=
    ContinuousLinearMap.ext fun x => (ha z x).trans (hroot z hz x).symm
  obtain ⟨π, hπ, huniq⟩ :=
    (existsUnique_harrisSignatureCentralCover_action_iff n d hn a τ hac).mpr hr
  refine ⟨π, ⟨?_, ?_⟩, ?_⟩
  · apply MonoidHom.ext
    intro s
    change π (harrisSignatureCentralCover n d (1, s)) = τ s
    simpa only [MonoidHom.comp_apply, MonoidHom.noncommCoprod_apply, map_one, one_mul] using
      DFunLike.congr_fun hπ (1, s)
  · intro z x
    have h : π (harrisSignatureCentralCover n d (z, 1)) = a z := by
      simpa only [MonoidHom.comp_apply, MonoidHom.noncommCoprod_apply, map_one, mul_one] using
        DFunLike.congr_fun hπ (z, 1)
    exact (DFunLike.congr_fun h x).trans (ha z x)
  · rintro π' ⟨hre, hsc⟩
    apply huniq π'
    apply MonoidHom.ext
    rintro ⟨z, s⟩
    apply ContinuousLinearMap.ext
    intro x
    rw [MonoidHom.comp_apply, MonoidHom.noncommCoprod_apply,
      harrisSignatureCentralCover_eq_mul, map_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, hsc, ha]
    exact congrArg (fun T : V →L[ℂ] V => c z • T x) (DFunLike.congr_fun hre s)

theorem hasDerivAt_extendHarrisDetOneProductAction
    (π : G →* (V →L[ℂ] V)) (τ : S →* (V →L[ℂ] V)) (k : I → ℤ)
    (hre : harrisDetOneProductRestrict π = τ)
    (hscalar : ∀ z x, π (harrisSignatureCircleScalar n d z) x = harrisScalarPowerCharacter k z • x)
    (T : Submodule ℂ V) (ξ : (I → sl (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ T)
    (hξ : ∀ (X : HarrisDetOneProductRealLie n d) (x : T),
      HasDerivAt (fun t : ℝ => τ (harrisDetOneProductExpCurve d X t) (x : V))
        (ξ (fun i => signatureDetOneLieInclusion (harrisPositiveRank n d i) (X i)) x : V) 0)
    (Y : HarrisUnitaryLieAlgebra n I) (hY : Y ∈ harrisUnitaryRealForm n I d) (x : T) :
    HasDerivAt (fun t : ℝ => π (harrisUnitaryExpCurve Y hY t) (x : V))
      (extendHarrisTracelessLieAction (fun i => (k i : ℂ)) ξ Y x : V) 0 := by
  let X := harrisTracelessRealProjection Y hY
  have hc : HasDerivAt (fun t : ℝ => harrisScalarPowerCharacter k (harrisTraceCircleCurve Y t))
      (∑ i, (k i : ℂ) * ((Y.matrices i).trace / (n : ℂ))) 0 :=
    hasDerivAt_harrisTraceCircleCurve_power Y hY k
  have hx : HasDerivAt (fun t : ℝ => harrisDetOneProductRestrict π
      (harrisDetOneProductExpCurve d X t) (x : V))
      (ξ (harrisTracelessLieProjection Y) x : V) 0 := by
    rw [hre]
    exact hξ X x
  have h := hasDerivAt_harrisUnitaryExpCurve_of_cover π (harrisScalarPowerCharacter k)
    hscalar Y hY x _ _ hc hx
  have hsum : (∑ i, ((Y.matrices i).trace / (n : ℂ)) * (k i : ℂ)) =
      ∑ i, (k i : ℂ) * ((Y.matrices i).trace / (n : ℂ)) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [extendHarrisTracelessLieAction_apply, hsum]
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Submodule.coe_add, Submodule.coe_smul] using h

end Langlands.Shimura.KottwitzReal
