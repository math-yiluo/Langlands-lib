import Langlands.Representation.Archimedean.RegularAdjointFixedPolynomial

/-! # Abelianness of the regular adjoint fixed space -/

noncomputable section

open Filter Function Langlands.Geometry.Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "ι" => Fin (Module.finrank ℝ 𝔤)
local notation "𝔟" => Module.finBasis ℝ 𝔤
local notation "B(" g ")" =>
  (conjugationDifference (E := E) I (g : G)⁻¹ : Module.End ℝ 𝔤)

/-- In the adjoint basis, one coordinate of the bracket of two columns
of the universal fixed-space polynomial matrix. -/
def adjointFixedSpaceBracketPolynomial (r : ℕ) (i j k : ι) : MvPolynomial (ι × ι) ℝ :=
  let P := fixedSpacePolynomialMatrix ι r
  ∑ a, ∑ b, MvPolynomial.C ((𝔟).repr ⁅𝔟 a, 𝔟 b⁆ k) * P a i * P b j

private theorem eval_adjointFixedSpaceBracketPolynomial (g : G) (r : ℕ) (i j k : ι) :
    let T : Module.End ℝ 𝔤 := fixedSpacePolynomialEnd r (B(g))
    MvPolynomial.eval (fun ab : ι × ι ↦ realAdjointMatrix I g ab.1 ab.2)
      (adjointFixedSpaceBracketPolynomial I r i j k) =
    (𝔟).repr ⁅T (𝔟 i), T (𝔟 j)⁆ k := by
  intro T
  let P := fixedSpacePolynomialMatrix ι r
  let ev := MvPolynomial.eval fun ab : ι × ι ↦ realAdjointMatrix I g ab.1 ab.2
  have hC (z : ℝ) : ev (MvPolynomial.C z) = z := by simp [ev]
  have hentry (s t : ι) : ev (P s t) = (𝔟).repr (T (𝔟 t)) s := by
    change (ev.mapMatrix P) s t = (𝔟).repr (T (𝔟 t)) s
    rw [evalMatrix_fixedSpacePolynomialMatrix_realAdjoint, LinearMap.toMatrixAlgEquiv_apply]
  change ev (∑ a, ∑ b, MvPolynomial.C ((𝔟).repr ⁅𝔟 a, 𝔟 b⁆ k) * P a i * P b j) =
    (𝔟).repr ⁅T (𝔟 i), T (𝔟 j)⁆ k
  let a (s : ι) := (𝔟).repr (T (𝔟 i)) s
  let b (s : ι) := (𝔟).repr (T (𝔟 j)) s
  have hi : ∑ s, a s • 𝔟 s = T (𝔟 i) := (𝔟).sum_repr _
  have hj : ∑ s, b s • 𝔟 s = T (𝔟 j) := (𝔟).sum_repr _
  calc
    _ = ∑ s, ∑ t, (𝔟).repr ⁅𝔟 s, 𝔟 t⁆ k * a s * b t := by
      simp only [map_sum, map_mul, hC, hentry, a, b]
    _ = (𝔟).repr ⁅∑ s, a s • 𝔟 s, ∑ t, b t • 𝔟 t⁆ k := by
      rw [sum_lie_sum, map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro s _
      rw [map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro t _
      simp only [smul_lie, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [hi, hj]

variable [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Harish-Chandra regularity gives an abelian adjoint fixed space
complementary to the infinitesimal orbit range. -/
theorem hasSplitAbelianAdjointFixedSpace_of_isHarishChandraRegular
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    (g : G) (hg : IsHarishChandraRegular I g) :
    HasSplitAbelianAdjointFixedSpace I g := by
  obtain ⟨r, hr, hP, a, hpatch⟩ := exists_regularAdjointFixedPolynomial I hG μ
  let T (u : G) : Module.End ℝ 𝔤 := fixedSpacePolynomialEnd r (B(u))
  have hT (u : G) (v : 𝔤) : B(u) (T u v) = 0 := LinearMap.congr_fun (hP u) v
  have hbasis (i j : ι) : ⁅T g (𝔟 i), T g (𝔟 j)⁆ = 0 := by
    apply (𝔟).repr.injective
    ext k
    rw [map_zero, Finsupp.zero_apply, ← eval_adjointFixedSpaceBracketPolynomial I g r i j k]
    refine eval_realAdjointMatrix_eq_zero_of_eventuallyEq I hG.2.2.1 μ _ (a := a) ?_ g
    filter_upwards [hpatch] with u hu
    rw [eval_adjointFixedSpaceBracketPolynomial]
    change (𝔟).repr ⁅T u (𝔟 i), T u (𝔟 j)⁆ k = 0
    rw [hu.1.2 _ _ (hT u (𝔟 i)) (hT u (𝔟 j)), map_zero, Finsupp.zero_apply]
  have hbracket (x y : 𝔤) : ⁅T g x, T g y⁆ = 0 := by
    have hexpand (v : 𝔤) : T g v = ∑ s, (𝔟).repr v s • T g (𝔟 s) := calc
      T g v = T g (∑ s, (𝔟).repr v s • 𝔟 s) := congrArg (T g) ((𝔟).sum_repr v).symm
      _ = _ := by simp only [map_sum, map_smul]
    rw [hexpand x, hexpand y, sum_lie_sum]
    simp [smul_lie, lie_smul, hbasis]
  have hcoeff : (B(g)).charpoly.coeff r ≠ 0 := by
    rw [← (hr g).mp hg, adjointGeneralizedFixedDimension_eq_natTrailingDegree]
    have hp : (B(g)).charpoly = shiftedAdjointCharpoly I g := by
      rw [conjugationDifference, inv_inv, shiftedAdjointCharpoly, Module.End.one_eq_id]
    rw [hp]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (LinearMap.charpoly_monic _).ne_zero
  refine ⟨isCompl_conjugationDifference_of_isHarishChandraRegular I hG μ g hg, ?_⟩
  intro x y hx hy
  have hx' : x ∈ LinearMap.ker (B(g)) := by rw [ker_conjugationDifference_inv]; exact hx
  have hy' : y ∈ LinearMap.ker (B(g)) := by rw [ker_conjugationDifference_inv]; exact hy
  have hTx : T g x = (B(g)).charpoly.coeff r • x :=
    fixedSpacePolynomialEnd_apply_of_mem_ker r (B(g)) hx'
  have hTy : T g y = (B(g)).charpoly.coeff r • y :=
    fixedSpacePolynomialEnd_apply_of_mem_ker r (B(g)) hy'
  have h := hbracket x y
  rw [hTx, hTy, smul_lie, lie_smul] at h
  exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hcoeff)).resolve_left hcoeff

end Langlands.Archimedean
