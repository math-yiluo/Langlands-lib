import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.WeightMinimum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Rational coordinates of a least-norm point -/

noncomputable section

open Set
open scoped BigOperators

namespace Langlands.Analysis

variable {ι J : Type*}

/-- View rational coordinates as a vector in real Euclidean space. -/
def realWeightCoordinates (q : ι → ℚ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => (q i : ℝ)

@[simp] theorem realWeightCoordinates_apply (q : ι → ℚ) (i : ι) :
    realWeightCoordinates q i = (q i : ℝ) :=
  rfl

variable [Fintype ι]

/-- The continuous real weight associated to a rational row vector. -/
def rationalWeight (q : ι → ℚ) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  innerSL ℝ (realWeightCoordinates q)

theorem rationalWeight_apply (q : ι → ℚ) (x : EuclideanSpace ℝ ι) :
    rationalWeight q x = ∑ i, (q i : ℝ) * x i := by
  simp [rationalWeight, PiLp.inner_apply, mul_comm]

/-- The point of least Euclidean norm in a region given by finitely many
rational affine lower bounds has rational coordinates. -/
theorem exists_rat_coordinates_of_leastNorm_weightRegion [Finite J]
    (w : J → ι → ℚ) (b : J → ℚ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ weightRegion (rationalWeight ∘ w) (fun j => (b j : ℝ)))
    (hmin : ∀ y ∈ weightRegion (rationalWeight ∘ w) (fun j => (b j : ℝ)),
      ‖x‖ ≤ ‖y‖) :
    ∃ q : ι → ℚ, realWeightCoordinates q = x := by
  classical
  let A := {j : J // rationalWeight (w j) x = (b j : ℝ)}
  let v (j : A) : EuclideanSpace ℝ ι := realWeightCoordinates (w j.val)
  let S := Submodule.span ℝ (Set.range v)
  have hv (j : A) : v j ∈ S := Submodule.subset_span (mem_range_self j)
  have hxS : x ∈ S := by
    rw [← S.orthogonal_orthogonal, Submodule.mem_orthogonal']
    intro y hy
    apply inner_eq_zero_of_active_weights (rationalWeight ∘ w) _ hx hmin
    intro j hj
    exact (S.mem_orthogonal y).mp hy (v ⟨j, hj⟩) (hv ⟨j, hj⟩)
  let _ := Fintype.ofFinite A
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ (v := v)).mp hxS
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Rat.cast_injective)
  have hcast (q : ℚ) : π (q : ℝ) = q :=
    congrArg (fun f : ℚ →ₗ[ℚ] ℚ => f q) hπ
  have hmul (c : ℚ) (r : ℝ) : π ((c : ℝ) * r) = c * π r := by
    rw [← smul_eq_mul, Rat.cast_smul_eq_qsmul, map_smul, smul_eq_mul]
  let q (i : ι) : ℚ := π (x i)
  have hqS : realWeightCoordinates q ∈ S := by
    refine (Submodule.mem_span_range_iff_exists_fun ℝ (v := v)).mpr ⟨fun j => (π (a j) : ℝ), ?_⟩
    ext i
    have hc : ∑ j : A, a j * (w j.val i : ℝ) = x i := by
      have h := congrArg (EuclideanSpace.proj i) ha
      rw [map_sum] at h
      simpa only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul, v,
        realWeightCoordinates_apply] using h
    have hq : ∑ j : A, π (a j) * w j.val i = q i := by
      simpa only [q, map_sum, mul_comm (a _) (_ : ℝ), hmul, mul_comm (w _ _)] using
        congrArg π hc
    change (EuclideanSpace.proj i) (∑ j : A, (π (a j) : ℝ) • v j) = (q i : ℝ)
    rw [map_sum]
    simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul, v,
      realWeightCoordinates_apply]
    exact_mod_cast hq
  have hactive (j : A) : rationalWeight (w j.val) (realWeightCoordinates q) = b j.val := by
    have hj := j.property
    rw [rationalWeight_apply] at hj ⊢
    simp only [realWeightCoordinates_apply]
    have hq : ∑ i, w j.val i * q i = b j.val := by
      simpa only [q, map_sum, hmul, hcast] using congrArg π hj
    exact_mod_cast hq
  let d := x - realWeightCoordinates q
  have hd : d ∈ S := S.sub_mem hxS hqS
  have hker : S ≤ LinearMap.ker (innerSL ℝ d).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply LinearMap.mem_ker.mpr
    change inner ℝ d (v j) = 0
    rw [real_inner_comm, show d = x - realWeightCoordinates q from rfl, inner_sub_right]
    change rationalWeight (w j.val) x - rationalWeight (w j.val) (realWeightCoordinates q) = 0
    rw [j.property, hactive, sub_self]
  have hd' : inner ℝ d d = 0 := LinearMap.mem_ker.mp (hker hd)
  exact ⟨q, (sub_eq_zero.mp (inner_self_eq_zero.mp hd')).symm⟩

end Langlands.Analysis
