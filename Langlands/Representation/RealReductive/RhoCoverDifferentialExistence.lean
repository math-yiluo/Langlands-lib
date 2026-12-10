import Langlands.Representation.RealReductive.CartanRootCharacterExponential
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-! # Differentiating a continuous character on the ρ-cover -/

noncomputable section

open Set Topology

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

private theorem exists_linearForm_exp_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [LocallyPathConnectedSpace E]
    {f : E → ℂ} (hf : Continuous f) (h0 : f 0 = 1)
    (hadd : ∀ X Y, f (X + Y) = f X * f Y) (hne : ∀ X, f X ≠ 0) :
    ∃ ℓ : E →ₗ[ℝ] ℂ, ∀ X, Complex.exp (ℓ X) = f X := by
  obtain ⟨g, ⟨hg0, hg⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (a₀ := (0 : E)) (e₀ := (0 : ℂ)) ⟨f, hf⟩ (by simpa using h0.symm) hne
  have hgexp (X : E) : Complex.exp (g X) = f X := congrFun hg X
  have hgadd : (fun p : E × E => g (p.1 + p.2)) = (fun p => g p.1 + g p.2) := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq ?_ ?_ ?_ (0, 0) ?_
    · exact g.continuous.comp (continuous_fst.add continuous_snd)
    · exact (g.continuous.comp continuous_fst).add (g.continuous.comp continuous_snd)
    · funext p
      apply Subtype.ext
      change Complex.exp (g (p.1 + p.2)) = Complex.exp (g p.1 + g p.2)
      simp only [Complex.exp_add, hgexp, hadd]
    · simp [hg0]
  let gAdd : E →+ ℂ :=
    { toFun := g
      map_zero' := hg0
      map_add' := fun X Y => congrFun hgadd (X, Y) }
  exact ⟨(gAdd.toRealLinearMap g.continuous).toLinearMap, hgexp⟩

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (h →ₗ[ℝ] ℂ)}

private theorem cartanZeroToCartan_injective : Function.Injective (R.cartanZeroToCartan h) :=
  (LinearEquiv.ofInjective _ (R.cartanInclusion_injective h)).symm.injective.comp
    (Submodule.inclusion_injective _)

private theorem rhoCoverExtend_coe (F : R.rhoCover h P → ℂ) (x : R.rhoCover h P) :
    R.rhoCoverExtend h P F ((x.val.1 : R.zeroGroup), (x.val.2 : ℂ)) = F x := by
  unfold rhoCoverExtend
  split
  next hx =>
    exact congrArg F (Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hx.choose_spec))
      (Units.ext (congrArg Prod.snd hx.choose_spec))))
  next hn => exact (hn ⟨x, rfl⟩).elim

/-- Every continuous character of the ρ-cover of a θ-stable Cartan has a differential. -/
theorem exists_isRhoCoverDifferential
    (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    (hP : R.IsCartanPositiveSystem h P)
    {η : R.rhoCover h P →* ℂˣ} (hη : Continuous η) :
    ∃ lam : h →ₗ[ℝ] ℂ, R.IsRhoCoverDifferential h P η lam := by
  let expCover := R.rhoCoverExp hR hh hP
  have hadd (X Y : R.cartanZeroLieAlgebra h) : expCover (X + Y) = expCover X * expCover Y :=
    R.rhoCoverExp_add hR hh hP X Y
  have hzero : expCover 0 = 1 := by
    have he := hadd 0 0
    rw [zero_add] at he
    exact mul_left_cancel (he.symm.trans (mul_one _).symm)
  have hcont : Continuous expCover := R.continuous_rhoCoverExp hR hh hP
  obtain ⟨ℓ, hℓ⟩ := exists_linearForm_exp_eq
    (Units.continuous_val.comp (hη.comp hcont))
    (by simp only [Function.comp_apply, hzero, map_one, Units.val_one])
    (fun X Y => by simp only [Function.comp_apply, hadd, map_mul, Units.val_mul])
    (fun X => Units.ne_zero (η (expCover X)))
  let i := R.cartanZeroToCartan h
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (R.cartanZeroToCartan_injective (h := h)))
  refine ⟨ℓ.comp p, fun x Y => ?_⟩
  have he : p (i Y) = Y := LinearMap.congr_fun hp Y
  have hcurve : R.rhoCoverCurve h P x.val Y =
      (((x * expCover Y).val.1 : R.zeroGroup), ((x * expCover Y).val.2 : ℂ)) := rfl
  rw [hcurve, R.rhoCoverExtend_coe, map_mul, Units.val_mul]
  change _ = _ * Complex.exp (ℓ (p (i Y)))
  rw [he, hℓ]
  rfl

end Langlands.RealReductive.RealReductiveGroup
