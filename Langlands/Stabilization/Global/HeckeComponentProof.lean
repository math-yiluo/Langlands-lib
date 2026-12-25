import Langlands.Stabilization.Global.HeckeComponent

/-! # The ordinary discrete distribution on one connected component: proof

The tuple `C.extend f` is realized at a cofinal family of finite levels by
`AdelicDiscrete.eventually_range`. At such a level the ordinary discrete
distribution is the finite sum of the projected component traces of the
chosen lifts. Off the chosen component the test is zero, and so is its
projected trace. On the chosen component every estimated lift with the same
central projection has the same projected trace.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction AdelicDiscrete

namespace Langlands.Stabilization.Global

universe w

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar
  Langlands.TraceFormula.Ordinary.componentFintype

/-- The projected trace of the zero test vanishes, given its estimates. -/
private theorem projected_zero {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    (D : DiscreteSystem.{w} G) (i : G.Index) (t : ℝ) (he : (D.component i).Estimated t 0) :
    (D.component i).projected t 0 = 0 := by
  refine ((D.component i).projected_expansion t 0 he).2.unique ?_
  convert hasSum_zero with π
  have h := π.val.character_smul (D.component i).dg _ (0 : ℂ)
    ((D.component i).traceable t 0 he π)
  rw [zero_smul, zero_mul] at h
  rw [ZeroMemClass.coe_zero, h, mul_zero]

namespace HeckeComponent

variable {F : Type} [Field F] [NumberField F] {Y : Site.{w} F} {X : HeckeStage F}
  (C : HeckeComponent Y X)

private theorem extend_self (f : X.D.space) : C.extend f C.index = C.restrict f := by
  simp [extend]

private theorem extend_ne (f : X.D.space) {j : Y.S.G.Index} (hj : j ≠ C.index) :
    C.extend f j = 0 := by
  simp [extend, hj]

/-- A refinement of the base level containing `W` at which the tuple is an extension. -/
private theorem exists_level (f : X.D.space) (W : Finset (Place F)) :
    ∃ M : Y.data.Level, DiscreteCoverage.Refines Y.level M ∧ W ⊆ M.V ∧
      ∃ u : M.Tests, AdelicDiscrete.extend M u = C.extend f := by
  obtain ⟨V, ⟨M, hM, r, u, hu⟩, hw⟩ :=
    ((eventually_range Y.level (C.extend f)).and (Filter.eventually_ge_atTop W)).exists
  exact ⟨M, r, hM.symm ▸ hw, u, hu⟩

/-- At a realizing level, the value is the finite-level discrete trace. -/
private theorem invariant_eq (f : X.D.space) (t : ℝ) (M : Y.data.Level) (u : M.Tests)
    (hu : AdelicDiscrete.extend M u = C.extend f) :
    discreteAt Y.data M t u = C.invariant t f := by
  rw [invariant, LinearMap.comp_apply, ← hu]
  rfl

/-- The lift at a realizing level is an estimated lift of the restriction. -/
private theorem exists_lift (f : X.D.space) (t : ℝ) :
    ∃ g : C.part.A.D.normOne, C.part.A.project g = (C.restrict f).val ∧ C.part.Estimated t g := by
  obtain ⟨M, r, -, u, hu⟩ := C.exists_level f ∅
  refine ⟨(M.test C.index).lift (u C.index), ?_, Y.estimated t M r u C.index⟩
  rw [(M.test C.index).project_lift, ← C.extend_self f, ← hu]
  rfl

private theorem onComponent (f : X.D.space) (t : ℝ) : C.OnComponent t f := by
  intro g hg he
  obtain ⟨M, r, -, u, hu⟩ := C.exists_level f ∅
  have hu' : ∀ i, (M.test i).adelic (u i) = C.extend f i := fun i => congr_fun hu i
  have hest := Y.estimated t M r u
  have key : C.invariant t f = C.part.projected t g := by
    rw [← C.invariant_eq f t M u hu]
    unfold discreteAt
    rw [Finset.sum_eq_single C.index]
    · refine (Y.data.component C.index).discreteAt_eq t (M.test C.index) (u C.index)
        (hest C.index) g he ?_
      rw [hg, ← (M.test C.index).adelic_apply, hu' C.index, C.extend_self f]
    · intro i _ hi
      have h0 : u i = 0 :=
        (M.test i).adelic_injective (by rw [hu' i, map_zero, C.extend_ne f hi])
      have hi' := hest i
      unfold DiscreteComponent.discreteAt
      rw [h0, map_zero] at hi' ⊢
      exact projected_zero Y.data i t hi'
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact ⟨key, key ▸ (C.part.projected_expansion t g he).2⟩

end HeckeComponent

/-- Component restriction of the ordinary discrete trace, also at cofinally
many finite sets of places. -/
theorem heckeComponent : HeckeComponentStatement.{w} := by
  intro F _ _ Y X C f
  refine ⟨C.extend_self f, fun j hj => C.extend_ne f hj,
    fun t => ⟨C.onComponent f t, C.exists_lift f t⟩, fun W => ?_⟩
  obtain ⟨M, r, hw, u, hu⟩ := C.exists_level f W
  exact ⟨M, r, hw, u, hu, fun t => C.invariant_eq f t M u hu⟩

end Langlands.Stabilization.Global
