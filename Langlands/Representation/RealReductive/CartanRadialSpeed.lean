import Langlands.Representation.RealReductive.CartanRadialDerivative
import Langlands.Representation.RealReductive.CasimirSquareDecomposition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The speed bound for the Cartan radius -/

noncomputable section

open scoped BigOperators ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "P" => Submodule.projectionOnto _ _ R.isCompl_realKAlgebra_pSpace.symm

private theorem form_pSpace_self_nonneg (X : R.pSpace) : 0 ≤ B.form X X := by
  rcases eq_or_ne (X : R.lieAlgebra) 0 with h | h
  · simp [h]
  · exact (B.pos_of_mem_pSpace X X.property h).le

/-- The functional `Y ↦ B(X, prₚ Y)` on the horizontal space has squared norm at most `B(X,X)`. -/
theorem sum_sq_form_cartan_projection_horizontalBasis_le (X : R.pSpace) :
    (∑ i, (B.form X (P (B.horizontalBasis i : R.lieAlgebra))) ^ 2) ≤ B.form X X := by
  let c (i : Fin (Module.finrank ℝ B.horizontalSubspace)) :=
    B.form X (P (B.horizontalBasis i : R.lieAlgebra))
  let s := ∑ i, (c i) ^ 2
  let H : B.horizontalSubspace := ∑ i, c i • B.horizontalBasis i
  have hcoords (i : Fin (Module.finrank ℝ B.horizontalSubspace)) :
      B.form (H : R.lieAlgebra) (B.horizontalBasis i) = c i := by
    change (B.form (B.horizontalSubspace.subtype (∑ j, c j • B.horizontalBasis j)))
      (B.horizontalBasis i) = c i
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Submodule.subtype_apply, B.form_horizontalBasis, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hH : B.form H H = s := by
    change B.form (H : R.lieAlgebra) (B.horizontalSubspace.subtype (∑ i, c i • B.horizontalBasis i)) = s
    simp only [map_sum, map_smul, Submodule.subtype_apply, smul_eq_mul, hcoords, s, pow_two]
  have hproj : B.form X (P (H : R.lieAlgebra)) = s := by
    change B.form X (R.pSpace.subtype (P (B.horizontalSubspace.subtype
      (∑ i, c i • B.horizontalBasis i)))) = s
    simp only [map_sum, map_smul, Submodule.subtype_apply, smul_eq_mul, s, pow_two]
    rfl
  have hbound := B.form_pSpace_projection_le_horizontal_projection (H : R.lieAlgebra)
  dsimp only at hbound
  rw [Submodule.projectionOnto_apply_left, hH] at hbound
  have hCS : (B.form X (P (H : R.lieAlgebra))) ^ 2 ≤
      B.form X X * B.form (P (H : R.lieAlgebra)) (P (H : R.lieAlgebra)) :=
    (B.form.restrict R.pSpace).apply_sq_le_of_symm B.form_pSpace_self_nonneg
      ⟨fun x y => B.isSymm.eq (x : R.lieAlgebra) (y : R.lieAlgebra)⟩ X (P (H : R.lieAlgebra))
  have hpos : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change s ≤ B.form X X
  rcases hpos.eq_or_lt with hzero | hs
  · rw [← hzero]
    exact B.form_pSpace_self_nonneg X
  · have hle := hCS.trans (mul_le_mul_of_nonneg_left hbound (B.form_pSpace_self_nonneg X))
    rw [hproj, pow_two] at hle
    exact le_of_mul_le_mul_right hle hs

/-- The radius regularized by adding `ε²` under the square root. -/
def smoothedCartanRadius (ε : ℝ) (g : G) : ℝ :=
  Real.sqrt (ε ^ 2 + B.cartanRadiusSq g)

theorem smoothedCartanRadius_pos {ε : ℝ} (hε : 0 < ε) (g : G) :
    0 < B.smoothedCartanRadius ε g :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (B.cartanRadiusSq_nonneg g))

theorem contMDiff_smoothedCartanRadius {ε : ℝ} (hε : 0 < ε) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℝ) ∞ (B.smoothedCartanRadius ε) := by
  intro g
  have hg : 0 < ε ^ 2 + B.cartanRadiusSq g :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (B.cartanRadiusSq_nonneg g)
  exact (Real.contDiffAt_sqrt hg.ne').contMDiffAt.comp g
    ((contMDiff_const.add B.contMDiff_cartanRadiusSq) g)

theorem hasDerivAt_smoothedCartanRadius_mul_exp {ε : ℝ} (hε : 0 < ε) (g : G) (Y : R.lieAlgebra) :
    HasDerivAt (fun t : ℝ => B.smoothedCartanRadius ε (g * R.exp (t • Y)))
      (B.form (R.cartanPFactor g) (P Y) / B.smoothedCartanRadius ε g) 0 := by
  have h : (fun t : ℝ => ε ^ 2 + B.cartanRadiusSq (g * R.exp (t • Y))) 0 =
      ε ^ 2 + B.cartanRadiusSq g := by simp
  have hpos : 0 < ε ^ 2 + B.cartanRadiusSq g :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (B.cartanRadiusSq_nonneg g)
  have hd := ((B.hasDerivAt_cartanRadiusSq_mul_exp g Y).const_add (ε ^ 2)).sqrt (h.trans_ne hpos.ne')
  simpa only [zero_smul, R.exp_zero, mul_one, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    smoothedCartanRadius] using hd

theorem deriv_smoothedCartanRadius_mul_exp_compact {ε : ℝ} (hε : 0 < ε) (g : G)
    (Y : R.realKAlgebra) :
    deriv (fun t : ℝ => B.smoothedCartanRadius ε (g * R.exp (t • (Y : R.lieAlgebra)))) 0 = 0 := by
  rw [(B.hasDerivAt_smoothedCartanRadius_mul_exp hε g (Y : R.lieAlgebra)).deriv]
  have hzero : P (Y : R.lieAlgebra) = 0 :=
    Submodule.projectionOnto_apply_right R.isCompl_realKAlgebra_pSpace.symm
      (⟨Y, Y.property⟩ : R.realKAlgebra.toSubmodule)
  simp [hzero]

/-- The sum of squared derivatives along the horizontal orthonormal basis is at most one. -/
theorem sum_sq_deriv_smoothedCartanRadius_mul_exp_horizontalBasis_le_one {ε : ℝ}
    (hε : 0 < ε) (g : G) :
    (∑ i, (deriv (fun t : ℝ => B.smoothedCartanRadius ε
      (g * R.exp (t • (B.horizontalBasis i : R.lieAlgebra)))) 0) ^ 2) ≤ 1 := by
  simp_rw [(B.hasDerivAt_smoothedCartanRadius_mul_exp hε g _).deriv, div_pow, ← Finset.sum_div]
  have hp := B.smoothedCartanRadius_pos hε g
  rw [div_le_one (sq_pos_of_pos hp), smoothedCartanRadius,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (B.cartanRadiusSq_nonneg g))]
  exact (B.sum_sq_form_cartan_projection_horizontalBasis_le (R.cartanPFactor g)).trans
    (le_add_of_nonneg_left (sq_nonneg ε))

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
