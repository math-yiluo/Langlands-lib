import Langlands.Representation.Archimedean.CoverCompactProductDerivative
import Langlands.Representation.RealReductive.Pair

/-!
# Left differentiation on a compact covering subgroup

The adjoint action converts an infinitesimal left translation into a right
translation with a direction depending continuously on the point.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Function Langlands.Analysis
open scoped Topology

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)

local notation "K" => R.coverMaximalCompact p
local notation "γ" => R.compactOneParameter p

/-- The adjoint action of the compact covering subgroup on its real Lie algebra. -/
def coverCompactAdjoint (k : K) (X : R.realKAlgebra) : R.realKAlgebra :=
  ⟨R.maximalCompactAdjoint ⟨p k, k.property⟩ X,
    R.maximalCompactAdjoint_mem_realKAlgebra ⟨p k, k.property⟩ X.property⟩

/-- The adjoint orbit of a compact Lie direction is continuous. -/
theorem continuous_coverCompactAdjoint (hp : IsFiniteCentralCover p) (X : R.realKAlgebra) :
    Continuous (fun k : K => R.coverCompactAdjoint p k X) := by
  apply continuous_induced_rng.2
  apply continuous_induced_rng.2
  have h : Continuous (fun k : K => R.toUnits (p k)) :=
    R.isEmbedding.continuous.comp (hp.isCoveringMap.continuous.comp continuous_subtype_val)
  have he (k : K) : ((R.coverCompactAdjoint p k X : R.lieAlgebra) : 𝔸) =
      (R.toUnits (p k) : 𝔸) * (X : 𝔸) * ((R.toUnits (p k))⁻¹ : 𝔸ˣ) := rfl
  exact (((Units.continuous_val.comp h).mul continuous_const).mul
    (Units.continuous_val.comp h.inv)).congr fun k => (he k).symm

/-- Conjugation of compact one-parameter subgroups on the cover. -/
theorem compactOneParameter_coverCompactAdjoint (hp : IsFiniteCentralCover p)
    (k : K) (X : R.realKAlgebra) (t : ℝ) :
    γ (R.coverCompactAdjoint p k X) (Multiplicative.ofAdd t) =
      k * γ X (Multiplicative.ofAdd t) * k⁻¹ := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, R.coe_compactOneParameter p hp,
    R.coverOneParameter_apply p hp]
  change R.coverExp p (t • R.adjoint (p k) (X : R.lieAlgebra)) = _
  rw [← map_smul]
  exact R.coverExp_adjoint p hp k (t • (X : R.lieAlgebra))

private theorem continuous_coverCompactAdjointCoordinate (hp : IsFiniteCentralCover p) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.realKAlgebra) (X : R.realKAlgebra) (i : Fin d) :
    Continuous (fun k : K => b.equivFun (R.coverCompactAdjoint p k⁻¹ X) i) :=
  (continuous_apply i).comp (b.equivFun.toContinuousLinearEquiv.continuous.comp
    ((R.continuous_coverCompactAdjoint p hp X).comp continuous_inv))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous linear combination of basis right derivatives for the
left derivative in a given compact Lie direction. -/
def coverCompactLeftDerivativeOfBasis (hp : IsFiniteCentralCover p) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.realKAlgebra) (X : R.realKAlgebra)
    (du : Fin d → C(K, V)) : C(K, V) where
  toFun k := ∑ i, b.equivFun (R.coverCompactAdjoint p k⁻¹ X) i • du i k
  continuous_toFun := by
    apply continuous_finsetSum _
    intro i _
    exact (R.continuous_coverCompactAdjointCoordinate p hp b X i).smul (du i).continuous

variable [CompactSpace (R.coverMaximalCompact p)]

/-- Continuous basis right derivatives give the supremum-norm derivative of
left translation along any compact Lie direction. -/
theorem hasDerivAt_coverCompactLeftTranslate_basis (hp : IsFiniteCentralCover p) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.realKAlgebra) (X : R.realKAlgebra)
    (u : C(K, V)) (du : Fin d → C(K, V))
    (hdu : ∀ i k, HasDerivAt (fun t : ℝ => u (k * γ (b i) (Multiplicative.ofAdd t))) (du i k) 0) :
    HasDerivAt (fun t : ℝ => compactLeftTranslate (γ X (Multiplicative.ofAdd t)) u)
      (R.coverCompactLeftDerivativeOfBasis p hp b X du) 0 := by
  apply hasDerivAt_compactLeftTranslate (γ X) (R.continuous_compactOneParameter p hp X)
  intro k
  have h := R.hasDerivAt_coverCompactRightTranslate_basis p hp b
    (R.coverCompactAdjoint p k⁻¹ X) u du hdu
  have hk := (ContinuousMap.evalCLM ℝ k).hasFDerivAt.comp_hasDerivAt 0 h
  have he (t : ℝ) : k * γ (R.coverCompactAdjoint p k⁻¹ X) (Multiplicative.ofAdd t) =
      γ X (Multiplicative.ofAdd t) * k := by
    rw [R.compactOneParameter_coverCompactAdjoint p hp]
    simp [← mul_assoc]
  change HasDerivAt (fun t : ℝ => u (γ X (Multiplicative.ofAdd t) * k))
    (∑ i, b.equivFun (R.coverCompactAdjoint p k⁻¹ X) i • du i k) 0
  simpa only [comp_def, ContinuousMap.evalCLM_apply, map_sum, map_smul,
    compactRightTranslate_apply, he] using hk

/-- The coefficient norms for a fixed direction give a bound for the
supremum norm of the left derivative. -/
theorem norm_coverCompactLeftDerivativeOfBasis_le (hp : IsFiniteCentralCover p) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.realKAlgebra) (X : R.realKAlgebra) :
    ∃ B ≥ (0 : ℝ), ∀ du : Fin d → C(K, V),
      ‖R.coverCompactLeftDerivativeOfBasis p hp b X du‖ ≤ B * ∑ i, ‖du i‖ := by
  let a (i : Fin d) : C(K, ℝ) :=
    ⟨fun k => b.equivFun (R.coverCompactAdjoint p k⁻¹ X) i,
      R.continuous_coverCompactAdjointCoordinate p hp b X i⟩
  let B := ∑ i, ‖a i‖
  refine ⟨B, by positivity, fun du => (ContinuousMap.norm_le _ (by positivity)).2 fun k => ?_⟩
  change ‖∑ i, a i k • du i k‖ ≤ B * ∑ i, ‖du i‖
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  refine mul_le_mul ?_ ((du i).norm_coe_le_norm k) (norm_nonneg _) (by positivity)
  exact ((a i).norm_coe_le_norm k).trans
    (Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ _))

end Langlands.RealReductive.RealReductiveGroup
