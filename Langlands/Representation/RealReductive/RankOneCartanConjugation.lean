import Langlands.Representation.RealReductive.UnitaryCoefficientDerivative
import Langlands.Representation.RealReductive.ProductExpChart
import Mathlib.Algebra.Lie.Sl2

/-! # Conjugation of a real split triple to its two Cartan lines -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : IsTopologicalRing (R.lieAlgebra →L[ℝ] R.lieAlgebra) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := ↥R.lieAlgebra)).toNonUnitalSeminormedRing

open NormedSpace

/-- The adjoint exponential on a vector killed by the third iterated bracket. -/
theorem adjoint_exp_smul_of_lie_three_eq_zero {X Y : R.lieAlgebra}
    (h : ⁅X, ⁅X, ⁅X, Y⁆⁆⁆ = 0) (t : ℝ) :
    R.adjoint (R.exp (t • X)) Y = Y + t • ⁅X,Y⁆ + (t^2/2) • ⁅X, ⁅X,Y⁆⁆ := by
  let D := R.continuousAd (t • X)
  let L := ContinuousLinearMap.apply ℝ R.lieAlgebra Y
  have hz : (D ^ 3) Y = 0 := by
    simp only [pow_succ, pow_zero, mul_apply_eq_comp, one_apply_eq_self, D,
      continuousAd_apply, smul_lie, lie_smul, h, smul_zero]
  rw [R.adjoint_exp_apply]
  change L (NormedSpace.exp D) = _
  rw [NormedSpace.exp_eq_tsum ℝ, L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) D)]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_smul]
    change ((Nat.factorial 0 : ℝ)⁻¹) • (D ^ 0) Y + ((Nat.factorial 1 : ℝ)⁻¹) • (D ^ 1) Y +
      ((Nat.factorial 2 : ℝ)⁻¹) • (D ^ 2) Y = _
    norm_num [pow_two, mul_apply_eq_comp, D, smul_lie, lie_smul, smul_smul, Nat.factorial]
    module
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (mt Finset.mem_range.mpr hn))
    rw [add_comm, pow_add, map_smul]
    change _ • (D ^ k * D ^ 3) Y = _
    rw [mul_apply_eq_comp, hz, map_zero, smul_zero]

variable {H E F Z : R.lieAlgebra} {b : G}

private theorem commutes_exp_of_fixed {X : R.lieAlgebra} (hb : R.adjoint b X = X) (s : ℝ) :
    Commute (R.exp (s • X)) b := by
  have h := R.exp_adjoint_eq b (s • X)
  rw [map_smul, hb] at h
  exact eq_mul_inv_iff_mul_eq.mp h

private theorem adjoint_exp_fixes {X : R.lieAlgebra} (hz : ⁅X,Z⁆ = 0) (s : ℝ) :
    R.adjoint (R.exp (s • X)) Z = Z := by
  simpa using adjoint_exp_smul_of_lie_eq_smul (R := R) (H := X) (X := Z) (r := 0)
    (by simpa using hz) s

private theorem adjoint_exp_negative (T : IsSl2Triple H E F) (s u v y : ℝ) :
    R.adjoint (R.exp (s • F)) (u • E + v • F + y • H) =
      u • E + (v + 2*s*y - s^2*u) • F + (y-s*u) • H := by
  have h₁ : ⁅F,E⁆ = -H := by rw [← lie_skew, T.lie_e_f]
  have h₂ : ⁅F,H⁆ = (2 : ℝ) • F := by rw [← lie_skew, T.lie_lie_smul_f ℝ, neg_neg]
  rw [adjoint_exp_smul_of_lie_three_eq_zero]
  · simp [lie_add, lie_smul, h₁, h₂]
    module
  · simp [lie_add, lie_smul, h₁, h₂]

/-- The positive ray of the split Cartan for positive invariant, and the
chosen ray of the compact Cartan for negative invariant. -/
def rankOneNormalVector (H E F : R.lieAlgebra) (q : ℝ) : R.lieAlgebra :=
  Real.sqrt |q| • (if 0 < q then H else E - F)

private theorem exists_adjoint_first_coordinate (T : IsSl2Triple H E F)
    (hbH : R.adjoint b H = H) (hbE : R.adjoint b E = E)
    (hzH : ⁅H,Z⁆ = 0) (hzE : ⁅E,Z⁆ = 0) {q u : ℝ} (hq : q ≠ 0) (hu : 0 < u) :
    ∃ (g : G) (v y : ℝ), Commute g b ∧ R.adjoint g Z = Z ∧ u*v+y^2 = q ∧
      R.adjoint g (rankOneNormalVector H E F q) = u • E + v • F + y • H := by
  let t := Real.sqrt |q|
  have ht : 0 < t := Real.sqrt_pos.mpr (abs_pos.mpr hq)
  have ht2 : t^2 = |q| := Real.sq_sqrt (abs_nonneg _)
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · let a := Real.log (u/t) / 2
    refine ⟨R.exp (a • H), -(t^2/u), 0, commutes_exp_of_fixed hbH a,
      adjoint_exp_fixes hzH a, ?_, ?_⟩
    · rw [mul_neg, mul_div_cancel₀ _ hu.ne', ht2, abs_of_neg hneg]
      ring
    have he := adjoint_exp_smul_of_lie_eq_smul (R := R) (T.lie_h_e_smul ℝ) a
    have hf := adjoint_exp_smul_of_lie_eq_smul (R := R) (H := H) (X := F) (r := -2)
      (by rw [neg_smul, T.lie_lie_smul_f ℝ]) a
    have h₁ : Real.exp (a * 2) = u/t := by
      rw [show a * 2 = Real.log (u/t) by unfold a; ring, Real.exp_log (div_pos hu ht)]
    have h₂ : Real.exp (a * -2) = t/u := by rw [mul_neg, Real.exp_neg, h₁, inv_div]
    rw [rankOneNormalVector, ite_eq_right (not_lt.mpr hneg.le), map_smul, map_sub, he, hf, h₁, h₂,
      smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ ht.ne', ← mul_div_assoc, ← sq]
    simp [t, sub_eq_add_neg]
  · let a := -u / (2*t)
    refine ⟨R.exp (a • E), 0, t, commutes_exp_of_fixed hbE a,
      adjoint_exp_fixes hzE a, by rw [mul_zero, zero_add, ht2, abs_of_pos hpos], ?_⟩
    have h₁ : ⁅E,H⁆ = -((2 : ℝ) • E) := by rw [← lie_skew, T.lie_h_e_smul ℝ]
    have h₂ : t * (a * 2) = -u := by unfold a; field_simp
    rw [rankOneNormalVector, ite_eq_left hpos, map_smul, adjoint_exp_smul_of_lie_three_eq_zero
      (by simp [h₁]), h₁]
    change t • _ = _
    simp [smul_add, smul_smul, h₂, add_comm]

/-- Away from the null cone with positive first root coordinate, conjugation
from a Cartan line can be chosen to commute with a specified group element
fixing the triple and to fix a specified centralizing Lie algebra element. -/
theorem exists_adjoint_rankOneNormalVector (T : IsSl2Triple H E F)
    (hbH : R.adjoint b H = H) (hbE : R.adjoint b E = E) (hbF : R.adjoint b F = F)
    (hzH : ⁅H,Z⁆ = 0) (hzE : ⁅E,Z⁆ = 0) (hzF : ⁅F,Z⁆ = 0)
    {u v y : ℝ} (hu : 0 < u) (hq : u*v+y^2 ≠ 0) :
    ∃ g : G, Commute g b ∧ R.adjoint g Z = Z ∧
      R.adjoint g (rankOneNormalVector H E F (u*v+y^2)) = u • E + v • F + y • H := by
  obtain ⟨g, w, a, hgb, hgz, hw, hg⟩ :=
    exists_adjoint_first_coordinate T hbH hbE hzH hzE hq hu
  let s := (a-y)/u
  have hy : a-s*u = y := by unfold s; rw [div_mul_cancel₀ _ hu.ne']; ring
  have hv : w + 2*s*a - s^2*u = v := by
    apply mul_left_cancel₀ hu.ne'
    calc
      _ = u*w+a^2-(a-s*u)^2 := by ring
      _ = u*v := by rw [hw, hy]; ring
  refine ⟨R.exp (s • F) * g, (commutes_exp_of_fixed hbF s).mul_left hgb, ?_, ?_⟩
  · rw [map_mul, LinearEquiv.mul_apply, hgz, adjoint_exp_fixes hzF]
  · rw [map_mul, LinearEquiv.mul_apply, hg, adjoint_exp_negative T, hv, hy]

/-- The corresponding translated exponentials are conjugate in the group. -/
theorem isConj_exp_rankOneNormalVector (T : IsSl2Triple H E F)
    (hbH : R.adjoint b H = H) (hbE : R.adjoint b E = E) (hbF : R.adjoint b F = F)
    (hzH : ⁅H,Z⁆ = 0) (hzE : ⁅E,Z⁆ = 0) (hzF : ⁅F,Z⁆ = 0)
    {u v y : ℝ} (hu : 0 < u) (hq : u*v+y^2 ≠ 0) :
    IsConj (b * R.exp (Z + rankOneNormalVector H E F (u*v+y^2)))
      (b * R.exp (Z + (u • E + v • F + y • H))) := by
  obtain ⟨g, hgb, hgz, hg⟩ := exists_adjoint_rankOneNormalVector T hbH hbE hbF hzH hzE hzF hu hq
  refine isConj_iff.mpr ⟨g, ?_⟩
  rw [← mul_assoc, hgb.eq, mul_assoc b, mul_assoc b, ← R.exp_adjoint_eq, map_add, hgz, hg]

end Langlands.RealReductive.RealReductiveGroup
