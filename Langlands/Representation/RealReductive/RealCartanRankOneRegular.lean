import Langlands.Representation.RealReductive.RealCartanRankOneQuadratic
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceRegularity
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Regularity of the fixed algebra at a rank-one Cartan wall -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Polynomial Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold
  Langlands.LinearLieGroup
open scoped Manifold ContDiff Matrix

namespace Langlands.RealReductive

local notation "V" => (Fin 3 → ℝ)

/-- The matrix of the adjoint operator on the split triple in the order
positive root vector, negative root vector, coroot. -/
def rankOneWallAdMatrix (x : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * x 2, 0, -2 * x 0; 0, -2 * x 2, 2 * x 1; -x 1, x 0, 0]

theorem charpoly_rankOneWallAdMatrix (x : V) :
    (rankOneWallAdMatrix x).charpoly = (X ^ 2 - C (4 * (x 0 * x 1 + x 2 ^ 2))) * X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  norm_num [Matrix.charmatrix_apply, rankOneWallAdMatrix]
  rw [show C (2 : ℝ) = 2 by simp [← one_add_one_eq_two],
    show C (4 : ℝ) = 4 by simpa using (map_ofNat (C : ℝ →+* ℝ[X]) 4)]
  ring

section Triple

variable {L Z : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
  {H E F : L} (T : IsSl2Triple H E F) (A : (Z × V) ≃ₗ[ℝ] L)
  (j : Z →ₗ[ℝ] L) (hj : ∀ z (l : L), ⁅j z, l⁆ = 0)
  (hA : ∀ z (x : V), A (z,x) = j z + (x 0 • E + x 1 • F + x 2 • H))

include T hj hA in
theorem charpoly_ad_of_central_sl2 (z : Z) (x : V) :
    (LieAlgebra.ad ℝ L (A (z,x))).charpoly =
      (X ^ 2 - C (4 * (x 0 * x 1 + x 2 ^ 2))) * X ^ (Module.finrank ℝ Z + 1) := by
  let M := (rankOneWallAdMatrix x).mulVecLin
  have he : A.symm.conj (LieAlgebra.ad ℝ L (A (z,x))) =
      LinearMap.prodMap (0 : Module.End ℝ Z) M := by
    apply LinearMap.ext
    rintro ⟨w, y⟩
    apply A.injective
    change A (A.symm ⁅A (z, x), A (w, y)⁆) = A (0, (rankOneWallAdMatrix x).mulVec y)
    rw [A.apply_symm_apply, hA, hA, hA, add_lie, hj, zero_add, lie_add,
      show ∀ l : L, ⁅l, j w⁆ = 0 from fun l => by rw [← lie_skew, hj, neg_zero], zero_add, map_zero,
      zero_add]
    have heh : ⁅E,H⁆ = -((2 : ℝ) • E) := by rw [← lie_skew, T.lie_h_e_smul ℝ]
    have hfh : ⁅F,H⁆ = (2 : ℝ) • F := by rw [← lie_skew, T.lie_h_f_nsmul]; simp [two_smul]
    have hfe : ⁅F,E⁆ = -H := by rw [← lie_skew, T.lie_e_f]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, T.lie_e_f, hfe,
      T.lie_h_e_smul ℝ, T.lie_h_f_nsmul, two_smul, heh, hfh]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, rankOneWallAdMatrix]
    module
  rw [← A.symm.charpoly_conj, he, LinearMap.charpoly_prodMap, LinearMap.charpoly_zero,
    Matrix.charpoly_mulVecLin, charpoly_rankOneWallAdMatrix, pow_succ]
  ring

include T hj hA in
theorem isRegular_of_central_sl2 (z : Z) (x : V) (hq : x 0 * x 1 + x 2 ^ 2 ≠ 0) :
    LieAlgebra.IsRegular ℝ (A (z,x)) := by
  obtain ⟨l, hl⟩ := LieAlgebra.exists_isRegular ℝ L
  obtain ⟨⟨w,y⟩, rfl⟩ := A.surjective l
  rw [LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank] at hl ⊢
  refine le_antisymm ?_ (LieAlgebra.rank_le_natTrailingDegree_charpoly_ad ℝ _)
  rw [← hl, charpoly_ad_of_central_sl2 T A j hj hA, charpoly_ad_of_central_sl2 T A j hj hA]
  have hn (r : ℝ) : (X ^ 2 - C r : ℝ[X]) ≠ 0 := (monic_X_pow_sub_C r (by decide : 2 ≠ 0)).ne_zero
  rw [natTrailingDegree_mul_X_pow (hn _), natTrailingDegree_mul_X_pow (hn _),
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by
      rw [map_sub, constantCoeff_apply, constantCoeff_apply, coeff_C_zero]; simp [hq])]
  omega

end Triple

namespace RealReductiveGroup.RealCartanRootTriple
open Filter MeasureTheory
open scoped _root_.Topology
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "a₀" => (b : G)
local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "K" => realAdjointFixedSubalgebra I a₀
local notation "HC" => IsHarishChandraClass (G := G) I
local notation "Split" => IsCompl (LinearMap.range (conjugationDifference I a₀))
  (LinearMap.ker (conjugationDifference I a₀))
local notation "Coord(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)

set_option maxHeartbeats 850000 in
/-- The nonzero quadratic levels consist of regular elements of the fixed algebra. -/
theorem isRegular_rankOneExponentialSliceCoordinates (hc : HC) (ha : Split)
    (z : rankOneRootKernel α) (x : V) (hq : x 0 * x 1 + x 2 ^ 2 ≠ 0) :
    LieAlgebra.IsRegular ℝ (show K from Coord(hc, ha) (z,x)) := by
  let e := R.expChartFixedLieEquiv a₀
  let H := P.rankOneWallCoroot (b := b)
  let E := P.rankOneWallPositive hh hα hb
  let F := P.rankOneWallNegative hh hα hb
  let j := rankOneRootKernelInclusion (α := α) (b := b)
  have t : IsSl2Triple H E F := P.rankOneWallIsSl2Triple hh hα hb
  have t' : IsSl2Triple (e H) (e E) (e F) := by
    refine ⟨fun h => t.h_ne_zero (e.injective (h.trans (map_zero e).symm)), ?_, ?_, ?_⟩
    · rw [← e.map_lie, t.lie_e_f]
    · rw [← e.map_lie, t.lie_h_e_nsmul, map_nsmul]
    · rw [← e.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul]
  let A : (rankOneRootKernel α × V) ≃ₗ[ℝ] K := Coord(hc, ha).toLinearEquiv
  refine isRegular_of_central_sl2 t' A (e.toLinearEquiv.toLinearMap.comp j) ?_ ?_ z x hq
  · intro w l
    obtain ⟨y, rfl⟩ := e.surjective l
    change ⁅e (j w), e y⁆ = 0
    rw [← e.map_lie, P.rankOneRootKernelInclusion_lie_eq_zero hh hα hb, map_zero]
  · intro w y
    change e (j w + (y 0 • E + y 1 • F + y 2 • H)) = e (j w) + _
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul]

/-- Near zero in the fixed algebra the translated exponential is regular
away from the null cone. -/
theorem eventually_regular_rankOneExponentialSlice
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hc : HC) (μ : Measure G) [μ.IsHaarMeasure] (ha : Split) :
    ∀ᶠ X : K in 𝓝 0, let x := (Coord(hc, ha).symm X).2
      x 0 * x 1 + x 2 ^ 2 ≠ 0 →
        IsHarishChandraRegular I (translatedCentralizerExponential I a₀ X) := by
  filter_upwards [eventually_isHarishChandraRegular_translatedCentralizerExponential_of_harishChandraClass
    I hc μ a₀ ha] with X hX
  intro x hx
  apply hX.mpr
  have h := P.isRegular_rankOneExponentialSliceCoordinates hh hα hb hc ha
    (Coord(hc, ha).symm X).1 (Coord(hc, ha).symm X).2 hx
  rwa [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply] at h

end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
