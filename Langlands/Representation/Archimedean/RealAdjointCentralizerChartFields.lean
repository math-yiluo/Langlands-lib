import Langlands.Geometry.Manifold.RealAdjointAffineSlice
import Langlands.HarmonicAnalysis.Distribution.SmoothChartVectorField

/-! # Moving vector fields on an affine real adjoint centralizer chart -/

noncomputable section

open Filter Module Set TopologicalSpace
open scoped ContDiff Topology
open Langlands.Algebra Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {s : L}

local notation "P" => LinearMap.range (LieAlgebra.ad ℝ L s)
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L
private local instance : CompleteSpace P := FiniteDimensional.complete ℝ P

/-- The continuous linear equivalence given by a product of adjoint exponentials. -/
def realAdjointParameterEquiv {d : ℕ} (b : Fin d → L) (q : Fin d → ℝ) : L ≃L[ℝ] L :=
  ContinuousLinearEquiv.unitsEquiv ℝ L (isUnit_adjointParameterProduct b q).unit

theorem coe_realAdjointParameterEquiv {d : ℕ} (b : Fin d → L) (q : Fin d → ℝ) :
    (realAdjointParameterEquiv b q : L →L[ℝ] L) = adjointParameterProduct b q :=
  (isUnit_adjointParameterProduct b q).unit_spec

theorem contDiff_realAdjointParameterEquiv_symm {d : ℕ} (b : Fin d → L) :
    ContDiff ℝ ∞ (fun q ↦ (realAdjointParameterEquiv b q).symm.toContinuousLinearMap) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  have hi := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) (realAdjointParameterEquiv b q)
  rw [coe_realAdjointParameterEquiv] at hi
  exact (hi.comp q (contDiff_adjointParameterProduct b).contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by
      change (realAdjointParameterEquiv b p).symm.toContinuousLinearMap =
        ContinuousLinearMap.inverse (adjointParameterProduct b p)
      rw [← coe_realAdjointParameterEquiv b p]
      exact (ContinuousLinearMap.inverse_equiv _).symm)

/-- The direct sum of the centralizer of the semisimple element and its adjoint range. -/
def realAdjointCentralizerSplit (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) :
    (Z × P) ≃L[ℝ] L :=
  let D : (Z × P) ≃ₗ[ℝ] L := (Z).toSubmodule.prodEquivOfIsCompl P
    (isCompl_adjointCentralizer_range hs)
  D.toContinuousLinearEquiv

theorem realAdjointCentralizerSplit_apply (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) (u : Z × P) :
    realAdjointCentralizerSplit hs u = (u.1 : L) + (u.2 : L) :=
  rfl

variable (s) in
/-- The centralizer action on the adjoint range, as a continuous map. -/
def realAdjointCentralizerTransverseCLM : Z →L[ℝ] P →L[ℝ] P :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (adjointCentralizerTransverseAction s)).toContinuousLinearMap

theorem realAdjointCentralizerTransverseCLM_apply (x : Z) (u : P) :
    (realAdjointCentralizerTransverseCLM s x u : L) = ⁅(x : L), (u : L)⁆ :=
  rfl

variable (s) in
/-- The inverse transverse adjoint action wherever the action is invertible. -/
def realAdjointCentralizerTransverseInverse (x : Z) : P →L[ℝ] P :=
  (realAdjointCentralizerTransverseCLM s x).inverse

theorem realAdjointCentralizerTransverseInverse_eq {x : Z} (a : P ≃ₗ[ℝ] P)
    (ha : (a : P →ₗ[ℝ] P) = adjointCentralizerTransverseAction s x) :
    realAdjointCentralizerTransverseInverse s x = a.toContinuousLinearEquiv.symm := by
  have h : (a.toContinuousLinearEquiv : P →L[ℝ] P) = realAdjointCentralizerTransverseCLM s x :=
    ContinuousLinearMap.ext fun u ↦ LinearMap.congr_fun ha u
  rw [realAdjointCentralizerTransverseInverse, ← h, ContinuousLinearMap.inverse_equiv]

variable (s) in
theorem contDiffOn_realAdjointCentralizerTransverseInverse :
    ContDiffOn ℝ ∞ (realAdjointCentralizerTransverseInverse s)
      {x | IsUnit (adjointCentralizerTransverseAction s x)} := by
  intro x hx
  let a := LinearMap.GeneralLinearGroup.toLinearEquiv hx.unit
  have h : (a.toContinuousLinearEquiv : P →L[ℝ] P) = realAdjointCentralizerTransverseCLM s x :=
    ContinuousLinearMap.ext fun u ↦ LinearMap.congr_fun hx.unit_spec u
  have hi := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) a.toContinuousLinearEquiv
  rw [h] at hi
  have hA : ContDiff ℝ ∞ (fun x : Z ↦ realAdjointCentralizerTransverseCLM s x) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Z) (F := P →L[ℝ] P)
      (realAdjointCentralizerTransverseCLM s)
  exact (hi.comp x hA.contDiffAt).contDiffWithinAt

section Chart

variable {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {e : OpenPartialHomeomorph ((Fin d → ℝ) × Y) L} {b : Fin d → L}

/-- The field obtained by applying the orbit parameter product to a fixed vector. -/
def realAdjointMovedVector (e : OpenPartialHomeomorph ((Fin d → ℝ) × Y) L)
    (b : Fin d → L) (u : L) (y : L) : L :=
  adjointParameterProduct b (e.symm y).1 u

theorem contDiffOn_realAdjointMovedVector
    (hi : ContDiffOn ℝ ∞ e.symm e.target) (u : L) :
    ContDiffOn ℝ ∞ (realAdjointMovedVector e b u) e.target := by
  exact ((contDiff_adjointParameterProduct b).comp_contDiffOn hi.fst).clm_apply contDiffOn_const

theorem fderiv_realAdjointMovedVector
    (hi : ContDiffOn ℝ ∞ e.symm e.target) (u v : L) {y : L} (hy : y ∈ e.target) :
    fderiv ℝ (realAdjointMovedVector e b u) y v =
      ⁅adjointParameterDirection b (e.symm y).1 (fderiv ℝ e.symm y v).1,
        realAdjointMovedVector e b u y⁆ := by
  let fst := ContinuousLinearMap.fst ℝ (Fin d → ℝ) Y
  have hi' := ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt
  have hq := fst.hasFDerivAt.comp y hi'
  have hb := ((contDiff_adjointParameterProduct b).differentiable (by simp)
    (e.symm y).1).hasFDerivAt
  have hd := (ContinuousLinearMap.apply ℝ L u).hasFDerivAt.comp y (hb.comp y hq)
  unfold realAdjointMovedVector
  rw [← fderiv_adjointParameterProduct_apply]
  exact DFunLike.congr_fun hd.fderiv v

theorem fderiv_realAdjointAffineSlice_chart
    {j : Y →L[ℝ] L} (hf : EqOn e (realAdjointAffineSlice b s j) e.source)
    {p : (Fin d → ℝ) × Y} (hp : p ∈ e.source) (v : (Fin d → ℝ) × Y) :
    fderiv ℝ e p v = adjointParameterProduct b p.1 (j v.2) +
      ⁅adjointParameterDirection b p.1 v.1, e p⁆ := by
  have hloc : (e : (Fin d → ℝ) × Y → L) =ᶠ[𝓝 p] realAdjointAffineSlice b s j :=
    Filter.mem_of_superset (e.open_source.mem_nhds hp) hf
  rw [hloc.fderiv_eq, fderiv_realAdjointAffineSlice, ← hf hp]

private theorem adjointParameterDirection_zero_vector (b : Fin d → L) (q : Fin d → ℝ) :
    adjointParameterDirection b q 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [adjointParameterDirection]
    change (0 : ℝ) • b 0 + NormedSpace.exp (q 0 • continuousRealLieAdjoint (b 0))
      (adjointParameterDirection (fun i : Fin d ↦ b i.succ) (fun i : Fin d ↦ q i.succ) 0) = 0
    rw [zero_smul, ih, map_zero, add_zero]

end Chart

section Centralizer

variable {d : ℕ} {e : OpenPartialHomeomorph ((Fin d → ℝ) × adjointCentralizer (K := ℝ) s) L}
  {b : Fin d → L}
  (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
  (hf : EqOn e (realAdjointAffineSlice b s (realAdjointCentralizerInclusion s)) e.source)

include he hi hf

/-- A moving centralizer vector has constant vertical coordinate field. -/
theorem chartVectorField_realAdjointMovedVector_centralizer (u : Z)
    {p : (Fin d → ℝ) × Z} (hp : p ∈ e.source) :
    chartVectorField e (realAdjointMovedVector e b (u : L)) p = (0, u) := by
  rw [chartVectorField, realAdjointMovedVector, e.left_inv hp]
  have h := fderiv_realAdjointAffineSlice_chart hf hp (0, u)
  simp only [adjointParameterDirection_zero_vector, zero_lie, add_zero] at h
  change fderiv ℝ e p (0, u) = adjointParameterProduct b p.1 (u : L) at h
  rw [← h, fderiv_chart_symm_apply_fderiv he hi hp]

/-- The transverse component of a conjugation parameter determined by a
moving transverse vector is the negative inverse transverse action. -/
theorem chartVectorField_realAdjointMovedVector_transverse
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) (u : P)
    {p : (Fin d → ℝ) × Z} (hp : p ∈ e.source)
    (hx : IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + p.2))) :
    let A := realAdjointParameterEquiv b p.1
    let x : Z := ⟨s, lie_self s⟩ + p.2
    let v := chartVectorField e (realAdjointMovedVector e b (u : L)) p
    let a := A.symm (adjointParameterDirection b p.1 v.1)
    ((realAdjointCentralizerSplit hs).symm a).2 =
      -(realAdjointCentralizerTransverseInverse s x u) := by
  intro A x v a
  let S := realAdjointCentralizerSplit hs
  have hA (w : L) : A w = adjointParameterProduct b p.1 w :=
    DFunLike.congr_fun (coe_realAdjointParameterEquiv b p.1) w
  have heq : e p = A (x : L) := by
    rw [hA, hf hp]
    rfl
  have hv : fderiv ℝ e p v = A (u : L) := by
    have h := fderiv_chart_symm_apply_fderiv (e := e.symm) hi he
      (e.map_source hp) (A (u : L))
    rw [OpenPartialHomeomorph.symm_symm, e.left_inv hp] at h
    change fderiv ℝ e p (fderiv ℝ e.symm (e p) (A (u : L))) = _ at h
    simpa only [v, chartVectorField, realAdjointMovedVector, e.left_inv hp, hA] using h
  have h := fderiv_realAdjointAffineSlice_chart hf hp v
  rw [hv, ← hA, heq, ← A.apply_symm_apply (adjointParameterDirection b p.1 v.1)] at h
  change A (u : L) = A (v.2 : L) + ⁅A a, A (x : L)⁆ at h
  have halie : ⁅A a, A (x : L)⁆ = A ⁅a, (x : L)⁆ := by
    simp only [hA, adjointParameterProduct_map_lie]
  rw [halie, ← map_add] at h
  have h' := A.injective h
  let aZ := (S.symm a).1
  let aP := (S.symm a).2
  have ha : a = (aZ : L) + (aP : L) := (S.apply_symm_apply a).symm
  rw [ha, add_lie, ← lie_skew (aP : L) (x : L),
    ← realAdjointCentralizerTransverseCLM_apply x aP, ← add_assoc] at h'
  have hsum : S (v.2 + ⁅aZ, x⁆, -(realAdjointCentralizerTransverseCLM s x aP)) =
      S (0, u) := by
    change (v.2 : L) + ⁅(aZ : L), (x : L)⁆ +
      -(realAdjointCentralizerTransverseCLM s x aP : L) = 0 + (u : L)
    rw [zero_add]
    exact h'.symm
  have htrans := congrArg Prod.snd (S.injective hsum)
  change -(realAdjointCentralizerTransverseCLM s x aP) = u at htrans
  let hax := LinearMap.GeneralLinearGroup.toLinearEquiv hx.unit
  rw [realAdjointCentralizerTransverseInverse_eq hax hx.unit_spec]
  change aP = -(hax.symm u)
  apply hax.injective
  rw [map_neg, hax.apply_symm_apply]
  change (↑hx.unit : P →ₗ[ℝ] P) aP = -u
  rw [hx.unit_spec]
  change realAdjointCentralizerTransverseCLM s x aP = -u
  simpa only [neg_neg] using congrArg (fun w : P ↦ -w) htrans

end Centralizer

end Langlands.Archimedean
