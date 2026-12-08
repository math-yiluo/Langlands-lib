import Langlands.Analysis.OneParameterExponential
import Langlands.Geometry.Manifold.GroupAdjointDifferential
import Langlands.Geometry.Manifold.BoundarylessConjugationSlice

/-! # The real adjoint exponential on one-parameter subgroups -/

noncomputable section

open Filter Function
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

open Langlands.Analysis.OneParameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- In the real endomorphism algebra, the adjoint action of the one-parameter
subgroup with initial velocity `X` is the exponential of `t ad X`. -/
theorem groupTangentConjugation_boundarylessOneParameterSubgroup
    (X : GroupLieAlgebra I G) (t : ℝ) :
    (groupTangentConjugation I (boundarylessOneParameterSubgroup X (Multiplicative.ofAdd t))
      : E →L[ℝ] E) = NormedSpace.exp (t • continuousLieAdjoint (G := G) I X) := by
  let γ (s : ℝ) := boundarylessOneParameterSubgroup X (Multiplicative.ofAdd s)
  let M (s : ℝ) : E →L[ℝ] E := groupTangentConjugation I (γ s)
  let D := continuousLieAdjoint (G := G) I X
  have hγ : Continuous γ := (isMIntegralCurve_boundarylessOneParameterSubgroup X).continuous
  have hγ₀ : γ 0 = 1 := map_one (boundarylessOneParameterSubgroup X)
  have hM₀ : M 0 = 1 := by
    change (groupTangentConjugation I (γ 0) : E →L[ℝ] E) = 1
    rw [hγ₀, groupTangentConjugation_one]
    rfl
  have hMmul (s u : ℝ) : M (s + u) = M s * M u := by
    have hγmul : γ (s + u) = γ s * γ u :=
      map_mul (boundarylessOneParameterSubgroup X) (Multiplicative.ofAdd s) (Multiplicative.ofAdd u)
    change (groupTangentConjugation I (γ (s + u)) : E →L[ℝ] E) =
      (groupTangentConjugation I (γ s) : E →L[ℝ] E) *
        (groupTangentConjugation I (γ u) : E →L[ℝ] E)
    rw [hγmul, groupTangentConjugation_mul]
    rfl
  have hD : HasDerivAt M D 0 := hasDerivAt_groupTangentConjugation I hγ₀
    hγ.continuousAt (hasDerivAt_boundarylessOneParameterSubgroup X)
  have hM : Continuous M := by
    rw [continuous_iff_continuousAt]
    intro u
    have hshift : ContinuousAt (fun s : ℝ ↦ M (s - u)) u :=
      hD.continuousAt.comp_of_eq (continuousAt_id.sub continuousAt_const) (sub_self u)
    have hprod := hshift.mul (continuousAt_const (y := M u))
    convert hprod using 1
    funext s
    change M s = M (s - u) * M u
    rw [← hMmul, sub_add_cancel]
  obtain ⟨A, hA, _⟩ := exists_exp_of_continuous_add_mul M hM hM₀ hMmul
  have hd : HasDerivAt M A 0 := by
    rw [funext hA]
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
  exact (hA t).trans (congrArg (fun B : E →L[ℝ] E ↦ NormedSpace.exp (t • B)) (hd.unique hD))

omit [I.Boundaryless] [T2Space G] [LieGroup I ∞ G] in
private theorem exp_endomorphism_apply_eq_self {D : E →L[ℝ] E} {v : E} (hv : D v = 0) :
    NormedSpace.exp D v = v := by
  have hpow (n : ℕ) : (D ^ (n + 1)) v = 0 := by
    rw [pow_succ]
    change (D ^ n) (D v) = 0
    rw [hv, map_zero]
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  change ev (NormedSpace.exp D) = v
  rw [NormedSpace.exp_eq_tsum ℝ]
  have h := ev.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) D)
  rw [h, tsum_eq_single 0]
  · simp [ev]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [ev, hpow n]

/-- The adjoint action of a one-parameter subgroup fixes each Lie algebra
element commuting with its generator. -/
theorem groupTangentConjugation_boundarylessOneParameterSubgroup_apply_eq_self
    (X Y : GroupLieAlgebra I G) (t : ℝ) (hXY : ⁅X, Y⁆ = 0) :
    groupTangentConjugation I (boundarylessOneParameterSubgroup X (Multiplicative.ofAdd t)) Y = Y := by
  have hD : (t • continuousLieAdjoint (G := G) I X : E →L[ℝ] E) (Y : E) = 0 := by
    rw [smul_apply, continuousLieAdjoint_apply, hXY, smul_zero]
  exact congrArg (fun A : E →L[ℝ] E ↦ A Y)
      (groupTangentConjugation_boundarylessOneParameterSubgroup I X t) |>.trans
    (exp_endomorphism_apply_eq_self hD)

variable [FiniteDimensional ℝ E]

/-- The product of one-parameter subgroups from an abelian tangent subspace
acts trivially on that subspace by the adjoint action. -/
theorem groupTangentConjugation_subspaceParameterProduct_apply_eq_self
    (P : Submodule ℝ E) (hP : ∀ X Y : P,
      ⁅(show GroupLieAlgebra I G from (X : E)), (show GroupLieAlgebra I G from (Y : E))⁆ = 0)
    (x v : P) :
    groupTangentConjugation I (subspaceParameterProduct I (G := G) P x) (v : E) = (v : E) := by
  let b := Module.finBasis ℝ P
  let γ (i : Fin (Module.finrank ℝ P)) :=
    boundarylessOneParameterSubgroup (show GroupLieAlgebra I G from (b i : E))
      (Multiplicative.ofAdd (b.equivFun x i))
  change groupTangentConjugation I (((List.finRange _).map γ).prod) (v : E) = (v : E)
  generalize List.finRange (Module.finrank ℝ P) = l
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, groupTangentConjugation_one]
    rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, groupTangentConjugation_mul]
    change groupTangentConjugation I (γ i)
      (groupTangentConjugation I ((l.map γ).prod) (v : E)) = (v : E)
    rw [ih]
    exact groupTangentConjugation_boundarylessOneParameterSubgroup_apply_eq_self
      I (show GroupLieAlgebra I G from (b i : E)) (v : E) (b.equivFun x i) (hP (b i) v)

end Langlands.Geometry.Manifold
