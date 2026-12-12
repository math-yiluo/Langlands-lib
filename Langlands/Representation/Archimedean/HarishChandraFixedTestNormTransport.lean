import Langlands.Representation.Archimedean.HarishChandraExponentialWeightedSliceEigen
import Batteries.Tactic.OpenPrivate

noncomputable section

open Function LieAlgebra Module TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

open private bilinFormLaplacian_comp_linearEquiv from
  Langlands.Representation.Archimedean.HarishChandraFixedNormTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "F(" a ")" => realAdjointFixedSubalgebra I a
local notation "Based(" a ")" => FixedLieAlgebraWithBasisNorm I a
private abbrev normTransportFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => normTransportFixedModule I a
local notation "D(" a ")" => conjugationDifference I a
local notation "Orbit(" a ")" => LinearMap.range (D(a))

variable {a : G}

/-- The chart that equips an open fixed slice with its finite-basis norm. -/
def fixedLieAlgebraNormChart (U : Opens Fixed(a)) : OpenPartialHomeomorph Fixed(a) Based(a) where
  toFun := (fixedLieAlgebraNormEquiv I a).symm
  invFun := fixedLieAlgebraNormEquiv I a
  source := U
  target := fixedLieAlgebraNormEquiv I a ⁻¹' (U : Set Fixed(a))
  map_source' z hz := by
    change (fixedLieAlgebraNormEquiv I a) ((fixedLieAlgebraNormEquiv I a).symm z) ∈ U
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  map_target' _ hz := hz
  left_inv' z _ := (fixedLieAlgebraNormEquiv I a).apply_symm_apply z
  right_inv' z _ := (fixedLieAlgebraNormEquiv I a).symm_apply_apply z
  open_source := U.isOpen
  open_target := U.isOpen.preimage (fixedLieAlgebraNormEquiv I a).continuous
  continuousOn_toFun := (fixedLieAlgebraNormEquiv I a).symm.continuous.continuousOn
  continuousOn_invFun := (fixedLieAlgebraNormEquiv I a).continuous.continuousOn

/-- The identity on test values between the two normed realizations of the
    fixed slice. -/
def fixedLieAlgebraNormTestEquiv (U : Opens Fixed(a)) :
    𝓓(chartTarget (fixedLieAlgebraNormChart I U), ℝ) ≃L[ℝ] 𝓓(U, ℝ) :=
  pullbackChartTestEquiv (fixedLieAlgebraNormChart I U)
    (fixedLieAlgebraNormEquiv I a).symm.contDiff.contDiffOn
    (fixedLieAlgebraNormEquiv I a).contDiff.contDiffOn

theorem fixedLieAlgebraNormTestEquiv_apply (U : Opens Fixed(a))
    (f : 𝓓(chartTarget (fixedLieAlgebraNormChart I U), ℝ)) (x : Fixed(a)) :
    fixedLieAlgebraNormTestEquiv I U f x = f ((fixedLieAlgebraNormEquiv I a).symm x) := by
  by_cases hx : x ∈ U
  · exact pullbackChartTestCLM_apply_of_mem _ _ f hx
  · have hy : (fixedLieAlgebraNormEquiv I a).symm x ∉ chartTarget (fixedLieAlgebraNormChart I U) := by
      change (fixedLieAlgebraNormEquiv I a) ((fixedLieAlgebraNormEquiv I a).symm x) ∉ U
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    exact ((fixedLieAlgebraNormTestEquiv I U f).zero_on_compl hx).trans (f.zero_on_compl hy).symm

set_option maxHeartbeats 600000 in
/-- The quadratic test operator commutes with the identity between the
    finite-basis and inherited slice norms. -/
theorem fixedLieAlgebraNormTestEquiv_bilinFormLaplacianTestCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ Fixed(a)) (hB : B.Nondegenerate) (b : Basis ι ℝ Fixed(a))
    (U : Opens Fixed(a)) (f : 𝓓(chartTarget (fixedLieAlgebraNormChart I U), ℝ)) :
    fixedLieAlgebraNormTestEquiv I U (bilinFormLaplacianTestCLM
      (E := Based(a)) B hB b f) =
      bilinFormLaplacianTestCLM B hB b (fixedLieAlgebraNormTestEquiv I U f) := by
  let e := (fixedLieAlgebraNormEquiv I a).symm
  let J := fixedLieAlgebraNormTestEquiv I U
  have hfun : (J f : Fixed(a) → ℝ) = f ∘ e := funext (fixedLieAlgebraNormTestEquiv_apply I U f)
  ext x
  have h := fixedLieAlgebraNormTestEquiv_apply I U (bilinFormLaplacianTestCLM (E := Based(a)) B hB b f) x
  calc
    J (bilinFormLaplacianTestCLM (E := Based(a)) B hB b f) x =
      bilinFormLaplacian (V := Based(a)) B hB b f (e x) :=
        h.trans (bilinFormLaplacianTestCLM_apply (E := Based(a)) B hB b f _)
    _ = bilinFormLaplacian B hB b (f ∘ e) x :=
      (bilinFormLaplacian_comp_linearEquiv e B hB b B hB b (fun _ _ => rfl) (fun _ => rfl) f x).symm
    _ = bilinFormLaplacianTestCLM B hB b (J f) x := by
      rw [← hfun]
      exact (bilinFormLaplacianTestCLM_apply B hB b (J f) x).symm

set_option maxHeartbeats 900000 in
/-- The adjoint divergence test operator commutes with the same norm
    transport. -/
theorem fixedLieAlgebraNormTestEquiv_adjointDivergenceTest
    [I.Boundaryless]
    (ha : IsCompl Orbit(a) (LinearMap.ker (D(a))))
    (U : Opens Fixed(a)) (X : F(a)) (f : 𝓓(chartTarget (fixedLieAlgebraNormChart I U), ℝ)) :
    let A : Based(a) →L[ℝ] Based(a) := continuousRealLieAdjoint (L := F(a)) X
    let K := exponentialSliceFixedAdjointField I a ha X
    fixedLieAlgebraNormTestEquiv I U (vectorFieldDivergenceTest A.contDiff.contDiffOn f) =
      vectorFieldDivergenceTest K.contDiff.contDiffOn (fixedLieAlgebraNormTestEquiv I U f) := by
  intro A K
  let e := (fixedLieAlgebraNormEquiv I a).symm
  let J := fixedLieAlgebraNormTestEquiv I U
  have hfun : (J f : Fixed(a) → ℝ) = f ∘ e := funext (fixedLieAlgebraNormTestEquiv_apply I U f)
  have he (z : Fixed(a)) : e (K z) = A (e z) :=
    exponentialSliceFixedAdjointField_apply I a ha X z
  have hconj : e.toLinearEquiv.conj K.toLinearMap = A.toLinearMap := by
    ext z
    change e (K (e.symm z)) = A z
    rw [he, e.apply_symm_apply]
  have hdiv (z : Fixed(a)) : vectorFieldDivergence K z = vectorFieldDivergence A (e z) := by
    have ht := LinearMap.trace_conj' K.toLinearMap e.toLinearEquiv
    rw [hconj] at ht
    simp only [vectorFieldDivergence, ContinuousLinearMap.fderiv]
    exact ht.symm
  ext z
  calc
    J (vectorFieldDivergenceTest A.contDiff.contDiffOn f) z =
      vectorFieldDivergenceTest A.contDiff.contDiffOn f (e z) :=
        fixedLieAlgebraNormTestEquiv_apply I U _ z
    _ = vectorFieldDivergenceTest K.contDiff.contDiffOn (J f) z := by
      rw [vectorFieldDivergenceTest_apply, vectorFieldDivergenceTest_apply, hfun,
        e.comp_right_fderiv, hdiv]
      change -(fderiv ℝ f (e z) (A (e z)) + f (e z) * vectorFieldDivergence A (e z)) =
        -(fderiv ℝ f (e z) (e (K z)) + f (e z) * vectorFieldDivergence A (e z))
      rw [he]

end Langlands.Archimedean
