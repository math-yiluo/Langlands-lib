import Langlands.Stabilization.Ordinary.RealizedTests
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.GroupScheme.Rational.PointTopology
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.TraceFormula.Ordinary.ComponentLocal
import Mathlib.Analysis.Matrix.Normed
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality

/-! # Testing archimedean plots by continuous homomorphisms -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme MeasureTheory
open Langlands.TraceFormula.Ordinary.RationalTest
open scoped CategoryTheory.MonObj Manifold ContDiff Classical Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace Langlands.Stabilization.Ordinary.RealizedTests.Lift

attribute [local instance] Component.pointTopology component_group

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {X Y : Type} [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]

/-- Smoothness detected by continuous representations in finite-dimensional algebras. -/
def Regular (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (p : M → X) : Prop :=
  Continuous p ∧ ∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    (r : X →* Aˣ), Continuous r → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,A) ∞ (fun x => (r (p x)).val)

theorem regular_const (x : X) : Regular E (fun _ : M => x) :=
  ⟨continuous_const, fun _ _ _ _ _ _ => contMDiff_const⟩

theorem Regular.map {p : M → X} (hp : Regular E p) (r : X →* Y) (hr : Continuous r) :
    Regular E (fun x => r (p x)) :=
  ⟨hr.comp hp.1, fun A _ _ _ f h => hp.2 A (f.comp r) (h.comp hr)⟩

theorem Regular.mul [ContinuousMul X] {p q : M → X} (hp : Regular E p) (hq : Regular E q) :
    Regular E (fun x => p x * q x) := by
  refine ⟨hp.1.mul hq.1, fun A _ _ _ f h => ?_⟩
  simp only [map_mul, Units.val_mul]
  exact contDiff_mul.contMDiff.comp ((hp.2 A f h).prodMk_space (hq.2 A f h))

theorem regular_pi {I : Type} [Fintype I] {H : I → Type} [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (H i)] [∀ i, ContinuousMul (H i)] {p : M → ∀ i, H i}
    (hp : ∀ i, Regular E (fun x => p x i)) : Regular E p := by
  have step (s : Finset I) : Regular E (fun x i => if i ∈ s then p x i else 1) := by
    induction s using Finset.induction_on with
    | empty => simpa using (regular_const (M := M) (E := E) (fun i => (1 : H i)))
    | @insert i s hi ih =>
      let m : H i →* (∀ j, H j) := ⟨⟨Pi.mulSingle i,Pi.mulSingle_one _⟩,Pi.mulSingle_mul i⟩
      convert ((hp i).map m (continuous_mulSingle i)).mul ih using 1
      funext x j
      by_cases hj : j = i
      · subst j; simp [m,hi]
      · simp [m,hj]
  simpa using step Finset.univ

private theorem regular_local {k : Type} [RCLike k] (C : Component k)
    (c : k →+* ℂ) (hc : Isometry c) (p : M → C.points)
    (hp : C.G.CoordinateSmooth (CommAlgCat.of k k) c 𝓘(ℝ,E)
      (fun x => GaloisPointComparison.rationalCoeffEquiv k C.G (p x))) : Regular E p := by
  let L : k →L[ℝ] ℂ := c.toAddMonoidHom.toRealLinearMap hc.continuous
  let : FiniteDimensional ℝ k := FiniteDimensional.of_injective L.toLinearMap hc.injective
  let := C.reductive.affineScheme
  let T := C.G.affinePoints (CommAlgCat.of k k)
  let := C.G.affinePointsTopologicalSpace (CommAlgCat.of k k)
  let P := Fin C.reductive.smoothDimension → k
  let := General.affineBaseChangeChartedSpace k k C.G C.reductive.smoothDimension_spec
  let := General.affineBaseChangeLieGroup k k C.G C.reductive.smoothDimension_spec
  let e := GaloisPointComparison.rationalCoeffEquiv k C.G
  let b := rationalPointsAffineHomeomorph C.G
  have he : ∀ x, b x = e x := fun x => (GaloisPointComparison.rationalCoeffEquiv_eq k C.G x).symm
  let t : C.points ≃ₜ T :=
    { e.toEquiv with continuous_toFun := b.continuous.congr he
                     continuous_invFun := b.symm.continuous.congr (fun y => e.injective
                       ((he _).symm.trans ((b.apply_symm_apply y).trans (e.apply_symm_apply y).symm))) }
  have h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,P) ∞ (fun x => e (p x)) := by
    apply (General.affineBaseChange_contMDiff_iff_coordinateSmooth k k C.G _
      C.reductive.smoothDimension_spec _).mpr
    obtain ⟨r, hr⟩ := L.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hc.injective)
    intro a
    convert (LinearMap.toContinuousLinearMap r).contDiff.contMDiff.comp (hp a) using 1
    funext x
    exact (LinearMap.congr_fun hr (C.G.affinePointEvaluation (CommAlgCat.of k k) (e (p x)) a)).symm
  have hinv : Continuous e.symm := t.symm.continuous
  refine ⟨(hinv.comp h.continuous).congr (fun x => e.symm_apply_apply (p x)), fun A _ _ _ r hr => ?_⟩
  let : ProperSpace k := FiniteDimensional.proper ℝ k
  let := component_hausdorff C
  let := component_locallyCompact C
  let : T2Space T := t.t2Space
  let : LocallyCompactSpace T := t.symm.isOpenEmbedding.locallyCompactSpace
  let : IsTopologicalGroup T := topologicalGroup_of_lieGroup 𝓘(ℝ,P) ∞
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let : CompleteSpace A := FiniteDimensional.complete ℝ _
  have hm := LinearLieGroup.finiteDimensionalUnitHomSmooth P T A Measure.haar
    (r.comp e.symm.toMonoidHom) (hr.comp hinv)
  convert (Units.contMDiff_val.comp hm).comp h using 1
  funext x
  exact congrArg (fun y => (r y : A)) (e.symm_apply_apply (p x)).symm

variable {F : Type} [Field F] [NumberField F]

theorem regular_joint (B : InfiniteData F) (j : B.Label) {p : M → B.Points j}
    (hp : B.IsPlot (E := E) j p) : Regular E p := by
  apply regular_pi
  intro w
  let : RCLike w.Completion := InfinitePlaceGroupPoints.completionRCLike F w
  exact regular_local (k := w.Completion) ((B w).C (j w)) _
    (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w) _ (hp w)

theorem Regular.height {p : M → X} (hp : Regular E p) {n : ℕ}
    (h : X →* Multiplicative (Fin n → ℝ)) (hc : Continuous h) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Fin n → ℝ) ∞ (fun x => (h (p x)).toAdd) := by
  apply contMDiff_pi_module_iff.mpr
  intro i
  let r : X →* ℝˣ := Real.expMonoidHom.toHomUnits.comp
    (((Pi.evalAddMonoidHom (fun _ : Fin n => ℝ) i).toMultiplicative).comp h)
  have hr : Continuous r := Units.isEmbedding_val₀.continuous_iff.mpr
    (Real.continuous_exp.comp ((continuous_apply i).comp (continuous_toAdd.comp hc)))
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun x => Real.exp ((h (p x)).toAdd i)) := hp.2 ℝ r hr
  intro x
  have hl : ContDiffAt ℝ ∞ Real.log (Real.exp ((h (p x)).toAdd i)) :=
    Real.contDiffAt_log.mpr (Real.exp_ne_zero _)
  exact (hl.contMDiffAt.comp x (hs x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (Real.log_exp _).symm)

open GeometricTests
attribute [local instance] partTopology

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
  {j : G.Indices V}

private theorem entry_smooth {p : M → Z.domain V j} (hp : Regular E (fun x => (p x).val))
    {d : Z.domain V j → ℂ} (hd : ArchEntry d) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun x => d (p x)) := by
  obtain ⟨w,hw,a,n,ρ,i,k,he⟩ := hd
  let v : V := ⟨Sum.inl w,hw⟩
  let C := (G.localGroup v.val).component (j v)
  let := component_affine C
  let e := NumberField.InfinitePlace.Completion.extensionEmbedding w
  let B := Matrix (Fin n) (Fin n) ℂ
  let r : C.points →* Bˣ := (Matrix.GeneralLinearGroup.map e).comp ρ.rationalMatrix
  have hr : Continuous r := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    exact continuous_matrix fun i k =>
      (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
        (ρ.continuous_rationalMatrix_entry i k)
  have h : Regular E (fun x => a * (p x).val v) :=
    (regular_const a).mul (hp.map (Pi.evalMonoidHom _ v) (continuous_apply v))
  let L : B →ₗ[ℝ] ℂ :=
    { toFun := fun m => m i k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  simp_rw [he]
  exact L.toContinuousLinearMap.contDiff.contMDiff.comp (h.2 B r hr)

/-- A continuous family in the height domain smooth under all finite-dimensional
representations pulls a geometric smooth test back to a smooth function. -/
theorem smooth_pull {f : Z.Domain V → ℂ} (hf : SmoothOnDomain Z V f)
    {p : M → Z.domain V j} (hp : Regular E (fun x => (p x).val)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun x => f ⟨j, p x⟩) := by
  intro x
  obtain ⟨I,hI,d,φ,hd,hφ,he⟩ := hf j (p x)
  have hc : Continuous p := continuous_induced_rng.mpr hp.1
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,I → ℂ) ∞ (fun y i => d i (p y)) :=
    contMDiff_pi_module_iff.mpr fun i => entry_smooth hp (hd i)
  exact ((hφ.contMDiff.comp hs) x).congr_of_eventuallyEq (hc.continuousAt.eventually he)

end Langlands.Stabilization.Ordinary.RealizedTests.Lift
