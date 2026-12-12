import Langlands.Representation.RealReductive.Schwartz
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Batteries.Tactic.OpenPrivate

/-! # Parameter derivatives and invariant group derivatives -/

set_option autoImplicit false

noncomputable section

open Langlands.LinearLieGroup
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open private zeroToUnits zeroExpStructure zeroRangeEquiv contMDiff_expCurve from
  Langlands.Representation.RealReductive.Schwartz

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint smoothness in the group exponential coordinates and the parameter. -/
abbrev IsJointlySmoothZeroGroupFamily (R : RealReductiveGroup A G) (u : V → R.zeroGroup → ℂ) :
    Prop :=
  ∀ (g : R.zeroGroup) (a : V),
    ContDiffAt ℝ ∞ (fun p : R.zeroGroupLieAlgebra × V => u p.2 (g * R.zeroGroupExp p.1)) (0, a)

private theorem contMDiff_jointFamily {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) :
    letI := (zeroExpStructure R).chartedSpace
    ContMDiff (𝓘(ℝ, R.zeroGroupLieAlgebra).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℂ) ∞
      (fun p : (zeroToUnits R).range × V => u p.2 ((zeroRangeEquiv R).symm p.1)) := by
  let := (zeroExpStructure R).chartedSpace
  rintro ⟨g, a⟩
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt, ModelWithCorners.range_prod]
  simp only [modelWithCornersSelf_coe, Set.range_id, Set.univ_prod_univ, contDiffWithinAt_univ,
    extChartAt_prod, PartialEquiv.prod_coe, PartialEquiv.prod_coe_symm,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
    Function.comp_def]
  have hg : extChartAt 𝓘(ℝ, R.zeroGroupLieAlgebra) g g = 0 := (zeroExpStructure R).chart_self g
  rw [hg]
  change ContDiffAt ℝ ∞ (fun p : R.zeroGroupLieAlgebra × V =>
    u p.2 ((zeroRangeEquiv R).symm (g * (zeroExpStructure R).expG p.1))) (0, a)
  simpa only [zeroGroupExp, map_mul, ContinuousMulEquiv.symm_apply_apply] using
    hu ((zeroRangeEquiv R).symm g) a

private theorem contDiff_jointFamily_exp {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (g : R.zeroGroup) :
    ContDiff ℝ ∞ (fun p : R.zeroGroupLieAlgebra × V => u p.2 (g * R.zeroGroupExp p.1)) := by
  let := (zeroExpStructure R).chartedSpace
  let := (zeroExpStructure R).lieGroup ∞
  have hfirst : ContMDiff 𝓘(ℝ, R.zeroGroupLieAlgebra × V) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞
      (fun p : R.zeroGroupLieAlgebra × V => (zeroRangeEquiv R) g * (zeroExpStructure R).expG p.1) :=
    contMDiff_const.mul ((zeroExpStructure R).contMDiff_expG.comp contDiff_fst.contMDiff)
  have hsecond : ContMDiff 𝓘(ℝ, R.zeroGroupLieAlgebra × V) 𝓘(ℝ, V) ∞ Prod.snd :=
    contDiff_snd.contMDiff
  simpa only [Function.comp_def, map_mul, ContinuousMulEquiv.symm_apply_apply, zeroGroupExp] using
    ((contMDiff_jointFamily hu).comp (hfirst.prodMk hsecond)).contDiff

private theorem contDiff_jointFamily_alongCurve {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (g : R.zeroGroup)
    {φ : (zeroToUnits R).range × ℝ → (zeroToUnits R).range}
    (hφ : letI := (zeroExpStructure R).chartedSpace
      ContMDiff (𝓘(ℝ, R.zeroGroupLieAlgebra).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞ φ) :
    ContDiff ℝ ∞ (fun p : (R.zeroGroupLieAlgebra × V) × ℝ =>
      u p.1.2 ((zeroRangeEquiv R).symm (φ ((zeroRangeEquiv R) g *
        (zeroExpStructure R).expG p.1.1, p.2)))) := by
  let := (zeroExpStructure R).chartedSpace
  let := (zeroExpStructure R).lieGroup ∞
  have hfirst : ContMDiff 𝓘(ℝ, (R.zeroGroupLieAlgebra × V) × ℝ) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞
      (fun p : (R.zeroGroupLieAlgebra × V) × ℝ =>
        (zeroRangeEquiv R) g * (zeroExpStructure R).expG p.1.1) :=
    contMDiff_const.mul ((zeroExpStructure R).contMDiff_expG.comp
      (contDiff_fst.comp contDiff_fst).contMDiff)
  have htime : ContMDiff 𝓘(ℝ, (R.zeroGroupLieAlgebra × V) × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd :=
    contDiff_snd.contMDiff
  have hparameter : ContMDiff 𝓘(ℝ, (R.zeroGroupLieAlgebra × V) × ℝ) 𝓘(ℝ, V) ∞
      (fun p : (R.zeroGroupLieAlgebra × V) × ℝ => p.1.2) :=
    (contDiff_snd.comp contDiff_fst).contMDiff
  exact ((contMDiff_jointFamily hu).comp ((hφ.comp (hfirst.prodMk htime)).prodMk hparameter)).contDiff

private theorem IsJointlySmoothZeroGroupFamily.curveDerivative {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) {φ : (zeroToUnits R).range × ℝ → (zeroToUnits R).range}
    (hφ : letI := (zeroExpStructure R).chartedSpace
      ContMDiff (𝓘(ℝ, R.zeroGroupLieAlgebra).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞ φ) :
    R.IsJointlySmoothZeroGroupFamily (fun a g =>
      deriv (fun t : ℝ => u a ((zeroRangeEquiv R).symm (φ ((zeroRangeEquiv R) g, t)))) 0) := by
  intro g a
  let F (p : R.zeroGroupLieAlgebra × V) (t : ℝ) :=
    u p.2 ((zeroRangeEquiv R).symm (φ ((zeroRangeEquiv R) g * (zeroExpStructure R).expG p.1, t)))
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := contDiff_jointFamily_alongCurve hu g hφ
  have hDeriv := hF.fderiv_apply
    (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (1 : ℝ))) (m := ∞) (n := ∞) (by simp)
  simpa only [fderiv_apply_one_eq_deriv, F, map_mul, zeroGroupExp,
    ContinuousMulEquiv.apply_symm_apply] using hDeriv.contDiffAt (x := (0, a))

private theorem contMDiff_leftExpCurve (X : R.zeroGroupLieAlgebra) :
    letI := (zeroExpStructure R).chartedSpace
    ContMDiff (𝓘(ℝ, R.zeroGroupLieAlgebra).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞
      (fun p : (zeroToUnits R).range × ℝ => p.1 * (zeroExpStructure R).expG (p.2 • X)) := by
  let := (zeroExpStructure R).chartedSpace
  let := (zeroExpStructure R).lieGroup ∞
  exact contMDiff_fst.mul (contMDiff_expCurve R X)

private theorem contMDiff_rightExpCurve (X : R.zeroGroupLieAlgebra) :
    letI := (zeroExpStructure R).chartedSpace
    ContMDiff (𝓘(ℝ, R.zeroGroupLieAlgebra).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞
      (fun p : (zeroToUnits R).range × ℝ => (zeroExpStructure R).expG (p.2 • X) * p.1) := by
  let := (zeroExpStructure R).chartedSpace
  let := (zeroExpStructure R).lieGroup ∞
  exact (contMDiff_expCurve R X).mul contMDiff_fst

private theorem IsJointlySmoothZeroGroupFamily.leftInvariantDerivative {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (X : R.zeroGroupLieAlgebra) :
    R.IsJointlySmoothZeroGroupFamily (fun a => R.leftInvariantDerivative X (u a)) := by
  intro g a
  change ContDiffAt ℝ ∞ (fun p : R.zeroGroupLieAlgebra × V =>
    deriv (fun t : ℝ => u p.2 (g * R.zeroGroupExp p.1 * R.zeroGroupExp (t • X))) 0) (0, a)
  simpa only [zeroGroupExp, map_mul,
    ContinuousMulEquiv.symm_apply_apply] using hu.curveDerivative (contMDiff_leftExpCurve X) g a

private theorem IsJointlySmoothZeroGroupFamily.rightInvariantDerivative {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (X : R.zeroGroupLieAlgebra) :
    R.IsJointlySmoothZeroGroupFamily (fun a => R.rightInvariantDerivative X (u a)) := by
  intro g a
  change ContDiffAt ℝ ∞ (fun p : R.zeroGroupLieAlgebra × V =>
    deriv (fun t : ℝ => u p.2 (R.zeroGroupExp (t • X) * (g * R.zeroGroupExp p.1))) 0) (0, a)
  simpa only [zeroGroupExp, map_mul,
    ContinuousMulEquiv.symm_apply_apply] using hu.curveDerivative (contMDiff_rightExpCurve X) g a

private theorem fderiv_partial_snd {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : D × V → ℂ} {y : D} {a : V} (hF : DifferentiableAt ℝ F (y, a)) (v : V) :
    fderiv ℝ (fun b => F (y, b)) a v = fderiv ℝ F (y, a) (0, v) := by
  have hι := (hasFDerivAt_const (𝕜 := ℝ) y a).prodMk (hasFDerivAt_id a)
  exact congrArg (fun L : V →L[ℝ] ℂ => L v) (hF.hasFDerivAt.comp a hι).fderiv

private theorem fderiv_partial_fst {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : D × V → ℂ} {y : D} {a : V} (hF : DifferentiableAt ℝ F (y, a)) (v : D) :
    fderiv ℝ (fun z => F (z, a)) y v = fderiv ℝ F (y, a) (v, 0) := by
  have hι := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const a y)
  exact congrArg (fun L : D →L[ℝ] ℂ => L v) (hF.hasFDerivAt.comp y hι).fderiv

private theorem IsJointlySmoothZeroGroupFamily.parameterDerivative {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (v : V) :
    R.IsJointlySmoothZeroGroupFamily (fun a g => fderiv ℝ (fun b => u b g) a v) := by
  intro g a
  have hF := contDiff_jointFamily_exp hu g
  have heq : ∀ p : R.zeroGroupLieAlgebra × V,
      fderiv ℝ (fun b => u b (g * R.zeroGroupExp p.1)) p.2 v =
        fderiv ℝ (fun q : R.zeroGroupLieAlgebra × V => u q.2 (g * R.zeroGroupExp q.1)) p (0, v) :=
    fun p => fderiv_partial_snd (hF.differentiable (by simp) p) v
  simp_rw [heq]
  exact ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffAt

private theorem mixedPartials_comm {F : ℝ × V → ℂ} (hF : ContDiff ℝ ∞ F) (a v : V) :
    fderiv ℝ (fun b => deriv (fun t => F (t, b)) 0) a v =
      deriv (fun t => fderiv ℝ (fun b => F (t, b)) a v) 0 := by
  have hF' : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hfst (b : V) : fderiv ℝ (fun t => F (t, b)) 0 1 = fderiv ℝ F (0, b) (1, 0) :=
    fderiv_partial_fst (hF.differentiable (by simp) (0, b)) 1
  have hsnd (t : ℝ) : fderiv ℝ (fun b => F (t, b)) a v = fderiv ℝ F (t, a) (0, v) :=
    fderiv_partial_snd (hF.differentiable (by simp) (t, a)) v
  simp_rw [← fderiv_apply_one_eq_deriv, hfst, hsnd]
  have h₁ := (hF'.clm_apply (contDiff_const (c := ((1, 0) : ℝ × V)))).differentiable
    (by simp) (0, a)
  have h₂ := (hF'.clm_apply (contDiff_const (c := ((0, v) : ℝ × V)))).differentiable
    (by simp) (0, a)
  rw [fderiv_partial_snd h₁, fderiv_partial_fst h₂,
    fderiv_clm_apply (hF'.differentiable (by simp) (0, a)) (differentiableAt_const (1, 0)),
    fderiv_clm_apply (hF'.differentiable (by simp) (0, a)) (differentiableAt_const (0, v))]
  simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    using (hF.contDiffAt.isSymmSndFDerivAt (x := (0, a)) (by simp)).eq (0, v) (1, 0)

private theorem parameterDerivative_curveDerivative {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (g : R.zeroGroup) (a v : V)
    {φ : (zeroToUnits R).range × ℝ → (zeroToUnits R).range}
    (hφ : letI := (zeroExpStructure R).chartedSpace
      ContMDiff (𝓘(ℝ, R.zeroGroupLieAlgebra).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞ φ) :
    fderiv ℝ (fun b =>
      deriv (fun t => u b ((zeroRangeEquiv R).symm (φ ((zeroRangeEquiv R) g, t)))) 0) a v =
      deriv (fun t =>
        fderiv ℝ (fun b => u b ((zeroRangeEquiv R).symm (φ ((zeroRangeEquiv R) g, t)))) a v) 0 := by
  let F (p : ℝ × V) := u p.2 ((zeroRangeEquiv R).symm (φ ((zeroRangeEquiv R) g, p.1)))
  have hparam : ContDiff ℝ ∞ (fun p : ℝ × V => (((0 : R.zeroGroupLieAlgebra), p.2), p.1)) :=
    (contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst
  have hF : ContDiff ℝ ∞ F := by
    simpa only [Function.comp_def, IsExpLieAlgebra.expG_zero, mul_one, F] using
      (contDiff_jointFamily_alongCurve hu g hφ).comp hparam
  exact mixedPartials_comm hF a v

private theorem parameterDerivative_leftInvariantDerivative {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (X : R.zeroGroupLieAlgebra)
    (g : R.zeroGroup) (a v : V) :
    fderiv ℝ (fun b => R.leftInvariantDerivative X (u b) g) a v =
      R.leftInvariantDerivative X (fun y => fderiv ℝ (fun b => u b y) a v) g := by
  simpa only [leftInvariantDerivative, zeroGroupExp, map_mul, ContinuousMulEquiv.symm_apply_apply]
    using parameterDerivative_curveDerivative hu g a v (contMDiff_leftExpCurve X)

private theorem parameterDerivative_rightInvariantDerivative {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (X : R.zeroGroupLieAlgebra)
    (g : R.zeroGroup) (a v : V) :
    fderiv ℝ (fun b => R.rightInvariantDerivative X (u b) g) a v =
      R.rightInvariantDerivative X (fun y => fderiv ℝ (fun b => u b y) a v) g := by
  simpa only [rightInvariantDerivative, zeroGroupExp, map_mul, ContinuousMulEquiv.symm_apply_apply]
    using parameterDerivative_curveDerivative hu g a v (contMDiff_rightExpCurve X)

private theorem mixedInvariantDerivative_smooth_and_commutes {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (left right : List R.zeroGroupLieAlgebra) :
    R.IsJointlySmoothZeroGroupFamily (fun a => R.mixedInvariantDerivative left right (u a)) ∧
      ∀ (g : R.zeroGroup) (a v : V),
        fderiv ℝ (fun b => R.mixedInvariantDerivative left right (u b) g) a v =
          R.mixedInvariantDerivative left right (fun y => fderiv ℝ (fun b => u b y) a v) g := by
  induction left with
  | nil =>
    induction right with
    | nil => exact ⟨hu, fun _ _ _ => rfl⟩
    | cons X right ih =>
      refine ⟨ih.1.rightInvariantDerivative X, fun g a v => ?_⟩
      change fderiv ℝ (fun b => R.rightInvariantDerivative X
        (R.mixedInvariantDerivative [] right (u b)) g) a v =
        R.rightInvariantDerivative X
          (R.mixedInvariantDerivative [] right (fun y => fderiv ℝ (fun b => u b y) a v)) g
      rw [parameterDerivative_rightInvariantDerivative ih.1]
      simp_rw [ih.2]
  | cons X left ih =>
    refine ⟨ih.1.leftInvariantDerivative X, fun g a v => ?_⟩
    change fderiv ℝ (fun b => R.leftInvariantDerivative X
      (R.mixedInvariantDerivative left right (u b)) g) a v =
      R.leftInvariantDerivative X
        (R.mixedInvariantDerivative left right (fun y => fderiv ℝ (fun b => u b y) a v)) g
    rw [parameterDerivative_leftInvariantDerivative ih.1]
    simp_rw [ih.2]

private theorem IsJointlySmoothZeroGroupFamily.contDiff_apply {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (g : R.zeroGroup) :
    ContDiff ℝ ∞ (fun a => u a g) := by
  have hι : ContDiff ℝ ∞ (fun a : V => ((0 : R.zeroGroupLieAlgebra), a)) :=
    contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def, zeroGroupExp, IsExpLieAlgebra.expG_zero, map_one, mul_one] using
    (contDiff_jointFamily_exp hu g).comp hι

private theorem iteratedFDeriv_parameter_succ {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (k : ℕ) (w : Fin k → V)
    (a v : V) (g : R.zeroGroup) :
    iteratedFDeriv ℝ (k + 1) (fun b => u b g) a (Fin.cons v w) =
      fderiv ℝ (fun b => iteratedFDeriv ℝ k (fun c => u c g) b w) a v := by
  have h := (hu.contDiff_apply g).iteratedFDeriv_right (m := ∞) (i := k) (by simp)
  simpa only [Fin.tail_cons, Fin.cons_zero] using
    ((h.differentiable (by simp) a).iteratedFDeriv_succ_apply_left' (m := Fin.cons v w))

private theorem IsJointlySmoothZeroGroupFamily.iteratedFDeriv {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (k : ℕ) (w : Fin k → V) :
    R.IsJointlySmoothZeroGroupFamily (fun a g => iteratedFDeriv ℝ k (fun b => u b g) a w) := by
  induction k with
  | zero => simpa only [iteratedFDeriv_zero_apply] using hu
  | succ k ih =>
    rw [← Fin.cons_self_tail w]
    simp_rw [iteratedFDeriv_parameter_succ hu]
    exact (ih (Fin.tail w)).parameterDerivative (w 0)

/-- Invariant group derivatives of a smooth parameter slice are smooth in the parameter.
Their first directional derivatives are evaluations of the next parameter slice. -/
theorem parameterDerivative_mixedInvariantDerivative {u : V → R.zeroGroup → ℂ}
    (hu : R.IsJointlySmoothZeroGroupFamily u) (k : ℕ) (w : Fin k → V)
    (left right : List R.zeroGroupLieAlgebra) (a : V) (g : R.zeroGroup) :
    DifferentiableAt ℝ (fun b =>
      R.mixedInvariantDerivative left right (fun y => iteratedFDeriv ℝ k (fun c => u c y) b w) g) a ∧
      ∀ v, fderiv ℝ (fun b =>
        R.mixedInvariantDerivative left right
          (fun y => iteratedFDeriv ℝ k (fun c => u c y) b w) g) a v =
        R.mixedInvariantDerivative left right
          (fun y => iteratedFDeriv ℝ (k + 1) (fun c => u c y) a (Fin.cons v w)) g := by
  obtain ⟨hsmooth, hcomm⟩ := mixedInvariantDerivative_smooth_and_commutes
    (hu.iteratedFDeriv k w) left right
  refine ⟨(hsmooth.contDiff_apply g).differentiable (by simp) a, fun v => ?_⟩
  rw [hcomm]
  simp_rw [iteratedFDeriv_parameter_succ hu]

end Langlands.RealReductive.RealReductiveGroup
