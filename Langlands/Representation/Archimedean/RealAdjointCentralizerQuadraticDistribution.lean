import Langlands.Representation.Archimedean.AdjointSliceInfinitesimalInvariance
import Langlands.Representation.Archimedean.RealAdjointCentralizerChartFields
import Langlands.Representation.Archimedean.RealAdjointCentralizerQuadraticRadial

/-! # Orbit derivatives and the quadratic drift on a real adjoint centralizer slice -/

noncomputable section

open Filter Module Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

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

section TransverseFields

variable {d : ℕ}

local notation "E" => (Fin d → ℝ) × Z

set_option maxHeartbeats 800000 in
/-- The derivative in a moving transverse field annihilates the normalized slice
distribution where the transverse adjoint action is invertible. -/
theorem eval_jacobianNormalizedRealAdjointCentralizer_transverseField_eq_zero
    {e : OpenPartialHomeomorph E L} {b : Fin d → L} {A : Opens L} {U : Opens E}
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hf : EqOn e (realAdjointAffineSlice b s (realAdjointCentralizerInclusion s)) e.source)
    (M : E ≃L[ℝ] L) (hU : U ≤ chartSource e) (hA : e.target ⊆ A)
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (hx : ∀ p ∈ U, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + p.2)))
    {T : 𝓓'(A, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    {W : L → L} (hW : ContDiffOn ℝ ∞ W e.target)
    (hWP : ∀ p ∈ U, (realAdjointParameterEquiv b p.1).symm (W (e p)) ∈ P)
    (f : 𝓓(U, ℝ)) :
    jacobianNormalizedOpenChartDistribution he hi M hU hA T
      (vectorFieldDivergenceTest ((contDiffOn_chartVectorField he hi hW).mono hU) f) = 0 := by
  let S := realAdjointCentralizerSplit hs
  let x (p : E) : Z := ⟨s, lie_self s⟩ + p.2
  let w (p : E) := (realAdjointParameterEquiv b p.1).symm (W (e p))
  let v (p : E) : P := (S.symm (w p)).2
  let a (p : E) := realAdjointCentralizerTransverseInverse s (x p) (v p)
  let c (p : E) := adjointParameterProduct b p.1 (-(a p : L))
  have hw : ContDiffOn ℝ ∞ w U :=
    ((contDiff_realAdjointParameterEquiv_symm b).comp contDiff_fst).contDiffOn.clm_apply
      ((hW.comp he e.mapsTo).mono hU)
  have hv : ContDiffOn ℝ ∞ v U :=
    ((S.symm : L →L[ℝ] Z × P).contDiff.comp_contDiffOn hw).snd
  have hxs : ContDiff ℝ ∞ x := contDiff_const.add contDiff_snd
  have ha : ContDiffOn ℝ ∞ a U :=
    (((contDiffOn_realAdjointCentralizerTransverseInverse s).comp hxs.contDiffOn hx).clm_apply hv)
  let jP : P →L[ℝ] L := (P).subtype.toContinuousLinearMap
  have hc : ContDiffOn ℝ ∞ c U :=
    ((contDiff_adjointParameterProduct b).comp contDiff_fst).contDiffOn.clm_apply
      (jP.contDiff.comp_contDiffOn ha).neg
  refine eval_chartDistribution_eq_zero_of_liftedLinearField he hi M hU hA hT
    ((contDiffOn_chartVectorField he hi hW).mono hU) hc (fun p hp ↦ ?_) f
  have hDW : fderiv ℝ e p (chartVectorField e W p) = W (e p) := by
    have h := fderiv_chart_symm_apply_fderiv (e := e.symm) hi he
      (e.map_source (hU hp)) (W (e p))
    simpa only [OpenPartialHomeomorph.symm_symm, e.left_inv (hU hp), chartVectorField] using h
  let u : P := ⟨w p, hWP p hp⟩
  have hu : S (0, u) = w p := by
    change (0 : L) + (u : L) = w p
    exact zero_add (w p)
  have hvp : (v p : L) = w p := by
    have h := congrArg S.symm hu
    rw [S.symm_apply_apply] at h
    exact (congrArg (fun z : Z × P ↦ (z.2 : L)) h).symm
  have hxinv := hx p hp
  let ai := LinearMap.GeneralLinearGroup.toLinearEquiv hxinv.unit
  have hai : (ai : P →ₗ[ℝ] P) = adjointCentralizerTransverseAction s (x p) := hxinv.unit_spec
  have hpa : adjointCentralizerTransverseAction s (x p) (a p) = v p := by
    change adjointCentralizerTransverseAction s (x p)
      (realAdjointCentralizerTransverseInverse s (x p) (v p)) = v p
    rw [realAdjointCentralizerTransverseInverse_eq ai hai]
    exact (LinearMap.congr_fun hai _).symm.trans (ai.apply_symm_apply (v p))
  have hbracket : continuousRealLieAdjoint (c p) (e p) = W (e p) := by
    change ⁅adjointParameterProduct b p.1 (-(a p : L)), e p⁆ = W (e p)
    have heq : e p = adjointParameterProduct b p.1 (x p : L) := hf (hU hp)
    nth_rw 1 [heq]
    rw [← adjointParameterProduct_map_lie, neg_lie, lie_skew,
      ← coe_adjointCentralizerTransverseAction_apply, hpa, hvp,
      ← coe_realAdjointParameterEquiv]
    exact (realAdjointParameterEquiv b p.1).apply_symm_apply _
  exact hDW.trans hbracket.symm

end TransverseFields

section Drift

variable {κ : Type*} [Fintype κ]

/-- The central component of the transverse bracket contraction on the slice. -/
def realAdjointCentralizerRadialDrift (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (c : Basis κ ℝ P) (u : κ → P) (x : Z) : Z :=
  ((realAdjointCentralizerSplit hs).symm
    (∑ i, ⁅(realAdjointCentralizerTransverseInverse s x (c i) : L), (u i : L)⁆)).1

theorem contDiffOn_realAdjointCentralizerRadialDrift
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) (c : Basis κ ℝ P) (u : κ → P) :
    ContDiffOn ℝ ∞ (realAdjointCentralizerRadialDrift hs c u)
      {x | IsUnit (adjointCentralizerTransverseAction s x)} := by
  let S := realAdjointCentralizerSplit hs
  let jP : P →L[ℝ] L := (P).subtype.toContinuousLinearMap
  let w (x : Z) := ∑ i, ⁅(realAdjointCentralizerTransverseInverse s x (c i) : L), (u i : L)⁆
  have hw : ContDiffOn ℝ ∞ w {x | IsUnit (adjointCentralizerTransverseAction s x)} := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    exact (continuousRealLieAdjoint.contDiff.comp_contDiffOn
      (jP.contDiff.comp_contDiffOn
        ((contDiffOn_realAdjointCentralizerTransverseInverse s).clm_apply contDiffOn_const))).clm_apply
      (contDiffOn_const (c := (u i : L)))
  exact ((S.symm : L →L[ℝ] Z × P).contDiff.comp_contDiffOn hw).fst

/-- On the invertible transverse locus, a contraction with dual transverse
bases gives the gradient of the logarithm of the absolute determinant. -/
theorem bilinForm_realAdjointCentralizerRadialDrift_eq_deriv_log
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L)
    (hnd : B.Nondegenerate) (hSymm : B.IsSymm) (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (c : Basis κ ℝ P) (u : κ → P) (hu : ∀ i (w : P), B (w : L) (u i : L) = c.repr w i)
    {x : Z} (hx : IsUnit (adjointCentralizerTransverseAction s x)) (y : Z) :
    B (realAdjointCentralizerRadialDrift hs c u x : L) (y : L) =
      deriv (fun t : ℝ ↦ Real.log |adjointTransverseDeterminant s (x + t • y)|) 0 := by
  let S := realAdjointCentralizerSplit hs
  let a := LinearMap.GeneralLinearGroup.toLinearEquiv hx.unit
  have ha : (a : P →ₗ[ℝ] P) = adjointCentralizerTransverseAction s x := hx.unit_spec
  let w := adjointTransverseDrift a c u
  have hw : (S.symm w).1 = realAdjointCentralizerRadialDrift hs c u x := by
    unfold realAdjointCentralizerRadialDrift
    rw [realAdjointCentralizerTransverseInverse_eq a ha]
    rfl
  have hsum : ((S.symm w).1 : L) + ((S.symm w).2 : L) = w := S.apply_symm_apply w
  have horth : B ((S.symm w).2 : L) (y : L) = 0 := by
    have hy : (y : L) ∈ B.orthogonal P := by
      rw [orthogonal_adjointRange_eq_centralizer B hB hnd]
      exact y.2
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hy) ((S.symm w).2 : L) (S.symm w).2.2
  calc
    _ = B w (y : L) := by
      rw [← hw]
      calc
        _ = B (((S.symm w).1 : L) + ((S.symm w).2 : L)) (y : L) := by
          rw [map_add, LinearMap.add_apply, horth, add_zero]
        _ = _ := congrArg (fun z ↦ B z (y : L)) hsum
    _ = _ := bilinForm_adjointTransverseDrift_eq_deriv_log B hB hSymm a ha c u hu y

variable {d : ℕ}

local notation "E" => (Fin d → ℝ) × Z

set_option maxHeartbeats 800000 in
/-- The central component of the negative transverse moving-basis correction
is the radial drift. The difference is in the transverse range. -/
theorem realAdjointMovedVector_transverseCorrection
    {e : OpenPartialHomeomorph E L} {b : Fin d → L}
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hf : EqOn e (realAdjointAffineSlice b s (realAdjointCentralizerInclusion s)) e.source)
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (c : Basis κ ℝ P) (u : κ → P) {p : E} (hp : p ∈ e.source)
    (hx : IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + p.2))) :
    let C := ∑ i, fderiv ℝ (realAdjointMovedVector e b (u i : L)) (e p)
      (realAdjointMovedVector e b (c i : L) (e p))
    (realAdjointParameterEquiv b p.1).symm C +
      (realAdjointCentralizerRadialDrift hs c u (⟨s, lie_self s⟩ + p.2) : L) ∈ P := by
  intro C
  let A := realAdjointParameterEquiv b p.1
  let S := realAdjointCentralizerSplit hs
  let x : Z := ⟨s, lie_self s⟩ + p.2
  let w := ∑ i, ⁅(realAdjointCentralizerTransverseInverse s x (c i) : L), (u i : L)⁆
  have hmove (v : L) : realAdjointMovedVector e b v (e p) = A v := by
    rw [realAdjointMovedVector, e.left_inv hp]
    exact (DFunLike.congr_fun (coe_realAdjointParameterEquiv b p.1) v).symm
  have hterm (i : κ) :
      A.symm (fderiv ℝ (realAdjointMovedVector e b (u i : L)) (e p)
        (realAdjointMovedVector e b (c i : L) (e p))) +
          ⁅(realAdjointCentralizerTransverseInverse s x (c i) : L), (u i : L)⁆ ∈ P := by
    let v := chartVectorField e (realAdjointMovedVector e b (c i : L)) p
    let a := A.symm (adjointParameterDirection b p.1 v.1)
    have ha : (S.symm a).2 = -(realAdjointCentralizerTransverseInverse s x (c i)) :=
      chartVectorField_realAdjointMovedVector_transverse he hi hf hs (c i) hp hx
    have hmap (z z' : L) : A ⁅z, z'⁆ = ⁅A z, A z'⁆ := by
      simp only [← hmove, realAdjointMovedVector, e.left_inv hp, adjointParameterProduct_map_lie]
    have hdiff : A.symm (fderiv ℝ (realAdjointMovedVector e b (u i : L)) (e p)
        (realAdjointMovedVector e b (c i : L) (e p))) = ⁅a, (u i : L)⁆ := by
      apply A.injective
      rw [A.apply_symm_apply, hmap, fderiv_realAdjointMovedVector hi _ _ (e.map_source hp),
        e.left_inv hp, hmove (u i : L)]
      change ⁅adjointParameterDirection b p.1 v.1, A (u i : L)⁆ = ⁅A a, A (u i : L)⁆
      rw [show A a = adjointParameterDirection b p.1 v.1 from A.apply_symm_apply _]
    have ha' : a = ((S.symm a).1 : L) +
        -(realAdjointCentralizerTransverseInverse s x (c i) : L) := by
      have h := (S.apply_symm_apply a).symm
      change a = ((S.symm a).1 : L) + ((S.symm a).2 : L) at h
      rw [ha] at h
      exact h
    rw [hdiff, ha', add_lie, neg_lie, add_assoc, neg_add_cancel, add_zero]
    exact (adjointCentralizerTransverseAction s (S.symm a).1 (u i)).2
  have hsum : A.symm C + w ∈ P := by
    dsimp only [C, w]
    rw [map_sum, ← Finset.sum_add_distrib]
    exact (P).sum_mem fun i _ ↦ hterm i
  have hw : w = ((S.symm w).1 : L) + ((S.symm w).2 : L) := (S.apply_symm_apply w).symm
  have hsub := (P).sub_mem hsum (S.symm w).2.2
  nth_rw 1 [hw] at hsub
  rw [← add_assoc, add_sub_cancel_right] at hsub
  exact hsub

end Drift

end Langlands.Archimedean
