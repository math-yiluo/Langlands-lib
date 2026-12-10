import Langlands.Algebra.AdjointCentralizerTransverseAction
import Langlands.Algebra.RealAdjointParameters
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! # Affine slices for the adjoint action of real Lie algebras -/

noncomputable section

open Set
open scoped ContDiff
open Langlands.Algebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

attribute [local instance 1100] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

section AffineSlice

variable {d : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The product of adjoint exponentials applied to an affine slice. -/
def realAdjointAffineSlice (b : Fin d → L) (s : L) (j : Z →L[ℝ] L)
    (p : (Fin d → ℝ) × Z) : L :=
  adjointParameterProduct b p.1 (s + j p.2)

theorem contDiff_realAdjointAffineSlice (b : Fin d → L) (s : L) (j : Z →L[ℝ] L) :
    ContDiff ℝ ∞ (realAdjointAffineSlice b s j) :=
  ((contDiff_adjointParameterProduct b).comp contDiff_fst).clm_apply
    (contDiff_const.add (j.contDiff.comp contDiff_snd))

theorem fderiv_realAdjointAffineSlice (b : Fin d → L) (s : L) (j : Z →L[ℝ] L)
    (p u : (Fin d → ℝ) × Z) :
    fderiv ℝ (realAdjointAffineSlice b s j) p u =
      adjointParameterProduct b p.1 (j u.2) +
        ⁅adjointParameterDirection b p.1 u.1, realAdjointAffineSlice b s j p⁆ := by
  let F := adjointParameterProduct b
  let fst := ContinuousLinearMap.fst ℝ (Fin d → ℝ) Z
  let J := j.comp (ContinuousLinearMap.snd ℝ (Fin d → ℝ) Z)
  have hF : HasFDerivAt F (fderiv ℝ F p.1) (fst p) :=
    ((contDiff_adjointParameterProduct b).differentiable (by simp) p.1).hasFDerivAt
  have h := (hF.comp p fst.hasFDerivAt).clm_apply (J.hasFDerivAt.const_add s)
  have heq := DFunLike.congr_fun h.fderiv u
  change fderiv ℝ (realAdjointAffineSlice b s j) p u =
    F p.1 (j u.2) + fderiv ℝ F p.1 u.1 (s + j p.2) at heq
  rw [fderiv_adjointParameterProduct_apply] at heq
  exact heq

variable [FiniteDimensional ℝ Z]

/-- If the differential at the base point is invertible, the affine slice map
gives a smooth chart with image in any prescribed neighborhood of that point. -/
theorem exists_realAdjointAffineSlice_chart (b : Fin d → L) (s : L) (j : Z →L[ℝ] L) (z : Z)
    (B : ((Fin d → ℝ) × Z) ≃L[ℝ] L) {A : Set L} (hA : IsOpen A) (hz : s + j z ∈ A)
    (hB : ∀ u : (Fin d → ℝ) × Z, B u = j u.2 + ⁅∑ i, u.1 i • b i, s + j z⁆) :
    ∃ e : OpenPartialHomeomorph ((Fin d → ℝ) × Z) L,
      (0, z) ∈ e.source ∧ e.target ⊆ A ∧
      EqOn e (realAdjointAffineSlice b s j) e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let : CompleteSpace ((Fin d → ℝ) × Z) := FiniteDimensional.complete ℝ _
  let f := realAdjointAffineSlice b s j
  let p := ((0 : Fin d → ℝ), z)
  have hf : ContDiff ℝ ∞ f := contDiff_realAdjointAffineSlice b s j
  have hp : f p = s + j z := by simp [p, f, realAdjointAffineSlice, one_apply_eq_self]
  have hd : HasFDerivAt f (B : ((Fin d → ℝ) × Z) →L[ℝ] L) p := by
    refine ((hf.differentiable (by simp) p).hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    change fderiv ℝ (realAdjointAffineSlice b s j) p u = B u
    rw [fderiv_realAdjointAffineSlice, hB]
    simp [p, realAdjointAffineSlice, adjointParameterDirection_zero, one_apply_eq_self]
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  let V := (fderiv ℝ f) ⁻¹' {D | ContinuousLinearMap.IsInvertible D} ∩ f ⁻¹' A
  have hV : IsOpen V := (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hf.continuous_fderiv (by simp))).inter (hA.preimage hf.continuous)
  let e' := e.restrOpen V hV
  have hsrc : p ∈ e'.source := by
    refine ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp), ?_, ?_⟩
    · change (fderiv ℝ f p).IsInvertible
      rw [hd.fderiv]
      exact ⟨B, rfl⟩
    · change f p ∈ A
      rw [hp]
      exact hz
  have he : ⇑e' = f := rfl
  refine ⟨e', hsrc, ?_, fun _ _ ↦ rfl, hf.contDiffOn, ?_⟩
  · intro y hy
    have h := (e'.map_target hy).2.2
    change f (e'.symm y) ∈ A at h
    rwa [← he, e'.right_inv hy] at h
  · intro y hy
    obtain ⟨D, hD⟩ := (e'.map_target hy).2.1
    have hder : HasFDerivAt e' (D : ((Fin d → ℝ) × Z) →L[ℝ] L) (e'.symm y) := by
      rw [he]
      exact ((hf.differentiable (by simp) _).hasFDerivAt).congr_fderiv hD.symm
    have hs : ContDiffAt ℝ ∞ e' (e'.symm y) := he ▸ hf.contDiffAt
    exact (e'.contDiffAt_symm hy hder hs).contDiffWithinAt

end AffineSlice

section Centralizer

variable (s : L)

local notation "P" => LinearMap.range (LieAlgebra.ad ℝ L s)
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace

private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace

private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

/-- The directions of the adjoint parameter product, chosen in the range of
the semisimple adjoint action. -/
def realAdjointCentralizerDirections : Fin (Module.finrank ℝ P) → L :=
  fun i ↦ (Module.finBasis ℝ P i : L)

/-- Inclusion of the real adjoint centralizer with its finite-basis norm. -/
def realAdjointCentralizerInclusion : Z →L[ℝ] L :=
  (Z).incl.toLinearMap.toContinuousLinearMap

private theorem sum_adjointRangeBasis (v : Fin (Module.finrank ℝ P) → ℝ) :
    ∑ i, v i • (Module.finBasis ℝ P i : L) =
      ((Module.finBasis ℝ P).equivFun.symm v : L) := by
  let b := Module.finBasis ℝ P
  have h := b.sum_repr (b.equivFun.symm v)
  rw [← b.equivFun_apply, b.equivFun.apply_symm_apply] at h
  change ∑ i, v i • (P).subtype (b i) = (P).subtype (b.equivFun.symm v)
  simpa only [map_sum, map_smul] using congrArg (P).subtype h

/-- The differential of the affine centralizer slice at the base point is the
direct-sum isomorphism after applying the negative transverse adjoint action. -/
def realAdjointCentralizerSliceEquiv (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) (z : Z)
    (hz : IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z))) :
    ((Fin (Module.finrank ℝ P) → ℝ) × Z) ≃L[ℝ] L :=
  let E := (Module.finBasis ℝ P).equivFun.symm.trans
    ((LinearMap.GeneralLinearGroup.toLinearEquiv hz.unit).trans (LinearEquiv.neg ℝ))
  ((E.prodCongr (LinearEquiv.refl ℝ Z)).trans
    ((P).prodEquivOfIsCompl (Z).toSubmodule (isCompl_adjointCentralizer_range hs).symm)).toContinuousLinearEquiv

theorem realAdjointCentralizerSliceEquiv_apply (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (z : Z) (hz : IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (u : (Fin (Module.finrank ℝ P) → ℝ) × Z) :
    realAdjointCentralizerSliceEquiv s hs z hz u = realAdjointCentralizerInclusion s u.2 +
      ⁅∑ i, u.1 i • realAdjointCentralizerDirections s i, s + realAdjointCentralizerInclusion s z⁆ := by
  simp only [realAdjointCentralizerDirections, sum_adjointRangeBasis]
  let v : P := (Module.finBasis ℝ P).equivFun.symm u.1
  change -((↑hz.unit : P →ₗ[ℝ] P) v : L) + (u.2 : L) =
    (u.2 : L) + ⁅(v : L), s + (z : L)⁆
  rw [hz.unit_spec, coe_adjointCentralizerTransverseAction_apply, lie_skew, add_comm]
  rfl

end Centralizer

end Langlands.Geometry.Manifold
