import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.SplitComponent
import Langlands.LinearAlgebra.FixedSpaceBilinearSplitting

/-! # Local conjugation coordinates on the Lie algebra -/

noncomputable section

set_option autoImplicit false

open LieAlgebra NormedSpace Set Langlands.LinearAlgebra Langlands.LinearLieGroup
open scoped ContDiff

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable (X : R.lieAlgebra)

local notation "D" => ad ℝ R.lieAlgebra X
local notation "P" => LinearMap.range D × LinearMap.ker D

/-- Conjugate \(X+V\) by \(\exp(-U)\), with \(U\) transverse and \(V\) in the adjoint kernel. -/
def lieAlgebraConjugationSlice (z : P) : R.lieAlgebra :=
  R.adjoint (R.exp (-(z.1 : R.lieAlgebra))) (X + (z.2 : R.lieAlgebra))

@[simp] theorem lieAlgebraConjugationSlice_zero :
    R.lieAlgebraConjugationSlice X 0 = X := by
  simp [lieAlgebraConjugationSlice]

private theorem hasFDerivAt_exp_linear_zero (f : P →L[ℝ] A) :
    HasFDerivAt (fun z => NormedSpace.exp (f z)) f 0 := by
  have h : HasFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) (f 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
  exact (h.comp 0 f.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

/-- At the origin, the derivative of the slice is the transverse adjoint action
plus the identity on the kernel. -/
theorem lieAlgebraConjugationSlice_coordinates
    (hc : IsCompl (LinearMap.range D) (LinearMap.ker D)) :
    ContDiffAt ℝ ∞ (R.lieAlgebraConjugationSlice X) (0 : P) ∧
      HasFDerivAt (R.lieAlgebraConjugationSlice X)
        (rangeKerSliceEquiv D hc).toContinuousLinearEquiv.toContinuousLinearMap (0 : P) := by
  let W := R.lieAlgebra.toSubmodule
  let U : P →L[ℝ] A :=
    W.subtypeL.comp ((LinearMap.range D).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _))
  let V : P →L[ℝ] A :=
    W.subtypeL.comp ((LinearMap.ker D).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _))
  let Φ (z : P) := NormedSpace.exp (-U z) * ((X : A) + V z) * NormedSpace.exp (U z)
  have hΦ : ContDiff ℝ ∞ Φ :=
    (((contDiff_exp A).comp U.contDiff.neg).mul (contDiff_const.add V.contDiff)).mul
      ((contDiff_exp A).comp U.contDiff)
  have he : R.lieAlgebraConjugationSlice X = subspaceProj W ∘ Φ := by
    funext z
    rw [Function.comp_apply]
    have hval : ((R.lieAlgebraConjugationSlice X z : R.lieAlgebra) : A) = Φ z := by
      rw [lieAlgebraConjugationSlice, R.coe_adjoint_apply, ← map_inv, ← R.exp_neg, neg_neg]
      simp only [Φ, R.coe_toUnits_exp]
      rfl
    rw [← hval]
    exact (subspaceProj_coe W _).symm
  rw [he]
  refine ⟨((subspaceProj W).contDiff.comp hΦ).contDiffAt, ?_⟩
  have hdU := hasFDerivAt_exp_linear_zero (R := R) (X := X) U
  have hdnegU := hasFDerivAt_exp_linear_zero (R := R) (X := X) (-U)
  have hdV : HasFDerivAt (fun z => (X : A) + V z) V 0 := V.hasFDerivAt.const_add (X : A)
  have hdΦ := (hdnegU.fun_mul' hdV).fun_mul' hdU
  refine ((subspaceProj W).hasFDerivAt.comp 0 hdΦ).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  have hd : (X : A) * U z + (V z + (-(U z)) * (X : A)) =
      (((D (z.1 : R.lieAlgebra) + (z.2 : R.lieAlgebra) : R.lieAlgebra)) : A) := by
    change (X : A) * U z + (V z + (-(U z)) * (X : A)) =
      ((X : A) * U z - U z * X) + V z
    noncomm_ring
  rw [ContinuousLinearMap.comp_apply]
  change _ = rangeKerSliceEquiv D hc z
  rw [rangeKerSliceEquiv_apply]
  simp only [add_apply, neg_apply, smul_apply, op_smul_eq_mul, smul_eq_mul,
    map_zero, NormedSpace.exp_zero, add_zero, one_mul, mul_one]
  rw [hd, subspaceProj_coe]

/-- When the adjoint range and kernel are complementary, the conjugation slice
gives an open chart around \(X\). -/
theorem exists_lieAlgebraConjugationSlice_chart
    (hc : IsCompl (LinearMap.range D) (LinearMap.ker D)) :
    ∃ e : OpenPartialHomeomorph P R.lieAlgebra, (0 : P) ∈ e.source ∧
      EqOn e (R.lieAlgebraConjugationSlice X) e.source := by
  obtain ⟨hs, hd⟩ := R.lieAlgebraConjugationSlice_coordinates X hc
  let e := hs.toOpenPartialHomeomorph _ hd (by simp)
  exact ⟨e, hs.mem_toOpenPartialHomeomorph_source hd (by simp), fun _ _ => rfl⟩

end Langlands.RealReductive.RealReductiveGroup
