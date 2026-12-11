import Langlands.Analysis.BilinFormWallNull
import Langlands.Analysis.CoordinateChamberIntegral
import Langlands.HarmonicAnalysis.Distribution.BoundaryIntegralCutoff

/-! # Removing a distributional defect with a chamber Green formula -/

noncomputable section

open Filter Module MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Analysis

set_option autoImplicit false

namespace Langlands.HarmonicAnalysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : Opens X}

/-- Data for a chamber contribution to a Green difference, with a second
form giving the local expression of the level function used for cutoff. -/
structure CoordinateChamberGreenData (Ω : Opens X) (n : ℕ) where
  positive : Finset (Fin (n + 1))
  form : LinearMap.BilinForm ℝ (Fin (n + 1) → ℝ)
  nondegenerate : form.Nondegenerate
  symmetric : form.IsSymm
  levelForm : LinearMap.BilinForm ℝ (Fin (n + 1) → ℝ)
  levelSymmetric : LinearMap.IsSymm levelForm
  levelRank : ∀ i ∈ positive, 1 < finrank ℝ (LinearMap.range levelForm)
  nonisotropic : ∀ i ∈ positive,
    let d := form.dualBasis nondegenerate (Pi.basisFun ℝ _) i
    levelForm d d ≠ 0
  orthogonal : ∀ i ∈ positive, ∀ x,
    levelForm (form.dualBasis nondegenerate (Pi.basisFun ℝ _) i) x = 0 ↔ x i = 0
  density : (Fin (n + 1) → ℝ) → ℂ
  densityContDiff : ContDiff ℝ 2 density
  test : 𝓓(Ω, ℝ) → (Fin (n + 1) → ℝ) → ℂ
  testContDiff : ∀ f, ContDiff ℝ 2 (test f)
  testHasCompactSupport : ∀ f, HasCompactSupport (test f)

variable {n : ℕ} (C : CoordinateChamberGreenData Ω n)

/-- The integrated Green difference on a coordinate chamber. -/
def coordinateChamberGreenIntegral (f : 𝓓(Ω, ℝ)) : ℂ :=
  let Δ := bilinFormLaplacian C.form C.nondegenerate (Pi.basisFun ℝ (Fin (n + 1)))
  ∫ x, (C.density x * Δ (C.test f) x - C.test f x * Δ C.density x)
    ∂coordinateChamberMeasure C.positive

private def wallInsertLinear (i : Fin (n + 1)) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := fun y ↦ i.insertNth (α := fun _ ↦ ℝ) 0 y
  map_add' v w := by
    funext j
    refine i.succAboveCases ?_ (fun k ↦ ?_) j <;> simp
  map_smul' c v := by
    funext j
    refine i.succAboveCases ?_ (fun k ↦ ?_) j <;> simp

private theorem ae_chamberGreen_level_ne_zero (i : Fin (n + 1)) (hi : i ∈ C.positive) :
    ∀ᵐ y ∂coordinateChamberWallMeasure C.positive i,
      C.levelForm (i.insertNth 0 y) (i.insertNth 0 y) ≠ 0 := by
  let d := C.form.dualBasis C.nondegenerate (Pi.basisFun ℝ (Fin (n + 1))) i
  let e := wallInsertLinear i
  let B := C.levelForm.comp e e
  obtain ⟨x, hx⟩ := exists_bilinForm_self_ne_zero_on_wall C.levelForm
    C.levelSymmetric d (C.nonisotropic i hi) (C.levelRank i hi)
  have hxi : (x : Fin (n + 1) → ℝ) i = 0 := (C.orthogonal i hi x).mp x.2
  have hx' : e (i.removeNth (x : Fin (n + 1) → ℝ)) = x := by
    change i.insertNth 0 (i.removeNth (x : Fin (n + 1) → ℝ)) = x
    rw [← hxi, Fin.insertNth_self_removeNth]
  have hv := ae_bilinForm_self_ne_zero B ⟨_, by
    change C.levelForm (e (i.removeNth (x : Fin (n + 1) → ℝ)))
      (e (i.removeNth (x : Fin (n + 1) → ℝ))) ≠ 0
    rwa [hx']⟩ (volume : Measure (Fin n → ℝ))
  rw [coordinateChamberWallMeasure_eq_restrict]
  exact ae_restrict_of_ae hv

private theorem isOpen_coordinateChamber (S : Finset (Fin (n + 1))) :
    IsOpen {x : Fin (n + 1) → ℝ | ∀ j ∈ S, 0 < x j} := by
  have h : {x : Fin (n + 1) → ℝ | ∀ j ∈ S, 0 < x j} =
      ⋂ j ∈ S, {x : Fin (n + 1) → ℝ | 0 < x j} := by
    ext x
    simp
  rw [h]
  exact isOpen_biInter_finset fun j _ ↦ isOpen_lt continuous_const (continuous_apply j)

private theorem wall_mem_closure_coordinateChamber (S : Finset (Fin (n + 1))) (i : Fin (n + 1))
    (y : Fin n → ℝ) (hy : ∀ j, i.succAbove j ∈ S → 0 < y j) :
    i.insertNth (0 : ℝ) y ∈ closure {x : Fin (n + 1) → ℝ | ∀ j ∈ S, 0 < x j} := by
  have hc : Continuous (fun t : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) t y) :=
    Continuous.finInsertNth (A := fun _ ↦ ℝ) i (f := id) (g := fun _ : ℝ ↦ y)
      continuous_id continuous_const
  have htend : Tendsto (fun t : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) t y)
      (𝓝[>] (0 : ℝ)) (𝓝 (i.insertNth 0 y)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro j
  refine i.succAboveCases ?_ (fun k hk ↦ ?_) j
  · intro _
    simpa using ht
  · simpa using hy k hk

private theorem ae_chamberGreen_flux_cutoff {q : X → ℝ} (hq : ContDiff ℝ ∞ q)
    (k : ℕ) (f : 𝓓(Ω, ℝ))
    (heq : EqOn (C.test (boundaryCutoffTest hq k f))
      (fun x ↦ boundaryCutoffProfile k (C.levelForm x x) • C.test f x)
      {x | ∀ j ∈ C.positive, 0 < x j})
    (i : Fin (n + 1)) (hi : i ∈ C.positive) :
    ∀ᵐ y ∂coordinateChamberWallMeasure C.positive i,
      coordinateChamberGreenFlux C.form C.nondegenerate C.density
          (C.test (boundaryCutoffTest hq k f)) i (i.insertNth 0 y) =
        boundaryCutoffProfile k (C.levelForm (i.insertNth 0 y) (i.insertNth 0 y)) •
          coordinateChamberGreenFlux C.form C.nondegenerate C.density
            (C.test f) i (i.insertNth 0 y) := by
  let A := {x : Fin (n + 1) → ℝ | ∀ j ∈ C.positive, 0 < x j}
  have hA : IsOpen A := isOpen_coordinateChamber C.positive
  let J := C.test (boundaryCutoffTest hq k f)
  let G := C.test f
  let P := fun x ↦ C.levelForm x x
  let w := boundaryCutoffProfile k ∘ P
  let WG := fun x ↦ w x • G x
  have hJ : ContDiff ℝ 2 J := C.testContDiff _
  have hG : ContDiff ℝ 2 G := C.testContDiff _
  have hP : ContDiff ℝ ∞ P :=
    C.levelForm.toContinuousBilinearMap.contDiff.clm_apply contDiff_id
  have hw : ContDiff ℝ ∞ w := (contDiff_boundaryCutoffProfile k).comp hP
  have hWG : ContDiff ℝ 2 WG := (hw.of_le (by simp)).smul hG
  have hD : EqOn (fderiv ℝ J) (fderiv ℝ WG) A := by
    intro x hx
    have h : J =ᶠ[𝓝 x] WG := Filter.mem_of_superset (hA.mem_nhds hx) heq
    exact h.fderiv_eq
  have hJc : EqOn J WG (closure A) := heq.closure hJ.continuous hWG.continuous
  have hDc := hD.closure (hJ.continuous_fderiv (by simp)) (hWG.continuous_fderiv (by simp))
  have hWall : MeasurableSet {y : Fin n → ℝ | ∀ j, i.succAbove j ∈ C.positive → 0 < y j} := by
    let S := Finset.univ.filter (fun j ↦ i.succAbove j ∈ C.positive)
    have hS : IsOpen {y : Fin n → ℝ | ∀ j ∈ S, 0 < y j} := by
      have h : {x : Fin n → ℝ | ∀ j ∈ S, 0 < x j} =
          ⋂ j ∈ S, {x : Fin n → ℝ | 0 < x j} := by
        ext x
        simp
      rw [h]
      exact isOpen_biInter_finset fun j _ ↦ isOpen_lt continuous_const (continuous_apply j)
    simpa [S] using hS.measurableSet
  rw [coordinateChamberWallMeasure_eq_restrict]
  filter_upwards [ae_restrict_mem hWall] with y hy
  let x := i.insertNth (α := fun _ ↦ ℝ) 0 y
  let d := C.form.dualBasis C.nondegenerate (Pi.basisFun ℝ (Fin (n + 1))) i
  have hx : x ∈ closure A := wall_mem_closure_coordinateChamber C.positive i y hy
  have hd : C.levelForm d x = 0 := (C.orthogonal i hi x).mpr (by simp [x])
  have hp : fderiv ℝ P x d = 0 := fderiv_bilinForm_self_wall_normal C.levelForm C.levelSymmetric hd
  have hwd : fderiv ℝ w x d = 0 := by
    unfold w
    rw [fderiv_comp x ((contDiff_boundaryCutoffProfile k).differentiable (by simp) _)
      (hP.differentiable (by simp) _), ContinuousLinearMap.comp_apply, hp, map_zero]
  have hW : fderiv ℝ WG x d = w x • fderiv ℝ G x d := by
    change fderiv ℝ (fun z ↦ w z • G z) x d = _
    rw [fderiv_fun_smul (hw.differentiable (by simp) x) (hG.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hwd, zero_smul, add_zero]
  change C.density x * fderiv ℝ J x d - J x * fderiv ℝ C.density x d =
    w x • (C.density x * fderiv ℝ G x d - G x * fderiv ℝ C.density x d)
  rw [hJc hx, hDc hx, hW]
  change _ - (w x • G x) * _ = _
  simp only [Complex.real_smul, mul_sub]
  ring

set_option maxHeartbeats 1000000 in
/-- A zero-level-supported defect vanishes when it has a finite chamber
Green formula and the chamber tests respect the corresponding cutoff. -/
theorem eq_zero_of_coordinateChamberGreenIntegrals [FiniteDimensional ℝ X]
    {q : X → ℝ} (hq : ContDiff ℝ ∞ q) (D : 𝓓'(Ω, ℂ))
    (hs : Distribution.dsupport D ∩ (Ω : Set X) ⊆ {x | q x = 0})
    {ι : Type*} [Fintype ι] {n : ι → ℕ} (C : ∀ a, CoordinateChamberGreenData Ω (n a))
    (hD : ∀ f, D f = ∑ a, coordinateChamberGreenIntegral (C a) f)
    (hcut : ∀ a k f, EqOn ((C a).test (boundaryCutoffTest hq k f))
      (fun x ↦ boundaryCutoffProfile k ((C a).levelForm x x) • (C a).test f x)
      {x | ∀ i ∈ (C a).positive, 0 < x i}) :
    D = 0 := by
  classical
  let Face := Σ a : ι, ↥(C a).positive
  let ν (s : Face) := coordinateChamberWallMeasure (C s.1).positive s.2
  let qH (s : Face) (y : Fin (n s.1) → ℝ) :=
    (C s.1).levelForm (s.2.val.insertNth 0 y) (s.2.val.insertNth 0 y)
  let F (f : 𝓓(Ω, ℝ)) (s : Face) (y : Fin (n s.1) → ℝ) :=
    -coordinateChamberGreenFlux (C s.1).form (C s.1).nondegenerate
      (C s.1).density ((C s.1).test f) s.2 (s.2.val.insertNth 0 y)
  refine eq_zero_of_boundaryIntegrals hq D hs ν qH ?_ ?_ F ?_ ?_ ?_
  · intro s
    have hc : Continuous (fun y : Fin (n s.1) → ℝ ↦
        s.2.val.insertNth (α := fun _ ↦ ℝ) 0 y) :=
      continuous_const.finInsertNth s.2.val continuous_id
    exact ((C s.1).levelForm.toContinuousBilinearMap.continuous.comp hc).clm_apply hc |>.measurable
  · intro s
    exact ae_chamberGreen_level_ne_zero (C s.1) s.2 s.2.property
  · intro f s
    exact (integrable_coordinateChamberGreenFlux_wall _ _ _ (C s.1).densityContDiff
      ((C s.1).testContDiff f) ((C s.1).testHasCompactSupport f) s.2).neg
  · intro f
    rw [hD, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    rw [coordinateChamberGreenIntegral, integral_coordinateChamberMeasure_green _ _ _
      (C a).symmetric (C a).densityContDiff ((C a).testContDiff f) ((C a).testHasCompactSupport f)]
    simp only [F, ν, integral_neg]
    symm
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (C a).positive (fun i ↦
      -(∫ y, coordinateChamberGreenFlux (C a).form (C a).nondegenerate
        (C a).density ((C a).test f) i (i.insertNth 0 y)
        ∂coordinateChamberWallMeasure (C a).positive i))
  · intro k f s
    filter_upwards [ae_chamberGreen_flux_cutoff (C s.1) hq k f (hcut s.1 k f) s.2 s.2.property]
      with y hy
    exact (congrArg Neg.neg hy).trans (smul_neg _ _).symm

end Langlands.HarmonicAnalysis
