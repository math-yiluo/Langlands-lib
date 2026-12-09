import Langlands.Representation.Archimedean.CoverOppositePeakWeight
import Mathlib.Topology.Instances.Matrix

/-!
# A uniform bound for the weighted opposite displacement

Cramer's rule gives an extension of the determinant times the opposite
displacement to the full maximal compact subgroup. Compactness bounds this
extension in the ambient module norm.
-/

set_option autoImplicit false

noncomputable section

open scoped Matrix

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "C" => contractionSpace P.regularUnit⁻¹
local notation "K" => R.maximalCompact

private def compactInverse (k : K) : 𝔸 :=
  ↑((R.toUnits (k : G))⁻¹ : 𝔸ˣ)

private theorem continuous_compactInverse : Continuous (compactInverse (R := R)) :=
  Units.continuous_coe_inv.comp (R.isEmbedding.continuous.comp continuous_subtype_val)

/-- The determinant times the opposite displacement, extended to all compact elements. -/
def compactOppositeScaledDisplacement (k : K) : C :=
  let e := Module.finBasis ℝ C
  let a := compactInverse k
  e.equivFun.symm <| (LinearMap.toMatrix e e (P.oppositeCompression a)).cramer
    (e.equivFun (-P.oppositeContractionProjection a))

theorem continuous_compactOppositeScaledDisplacement :
    Continuous P.compactOppositeScaledDisplacement := by
  classical
  let e := Module.finBasis ℝ C
  let A (k : K) := LinearMap.toMatrix e e (P.oppositeCompression (compactInverse k))
  let d (k : K) := e.equivFun (-P.oppositeContractionProjection (compactInverse k))
  have hA (i j : _) : Continuous (fun k => A k i j) := by
    let L := (e.coord i).comp ((LinearMap.applyₗ (e j)).comp P.oppositeCompression)
    simp only [A, LinearMap.toMatrix_apply]
    exact L.continuous_of_finiteDimensional.comp (continuous_compactInverse (R := R))
  have hd (i : _) : Continuous (fun k => d k i) :=
    ((e.coord i).continuous_of_finiteDimensional.comp
      (P.oppositeContractionProjection.continuous_of_finiteDimensional.comp
        (continuous_compactInverse (R := R))).neg)
  exact e.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
    ((continuous_matrix hA).matrix_cramer (continuous_pi hd))

theorem compactOppositeScaledDisplacement_eq_smul (k : K)
    {b n : 𝔸ˣ} (h : R.toUnits (k : G) * b = n)
    (hb : b ∈ P.parabolicUnits) (hn : n ∈ P.oppositePair.contractUnits) :
    P.compactOppositeScaledDisplacement k =
      (P.oppositeCompression (↑((R.toUnits (k : G))⁻¹ : 𝔸ˣ) : 𝔸)).det •
        (⟨(n : 𝔸) - 1, P.sub_one_mem_oppositeContractionSpace hn⟩ : C) := by
  classical
  let e := Module.finBasis ℝ C
  let T := P.oppositeCompression (compactInverse k)
  let A := LinearMap.toMatrix e e T
  let x : C := ⟨(n : 𝔸) - 1, P.sub_one_mem_oppositeContractionSpace hn⟩
  have hx : T x = -P.oppositeContractionProjection (compactInverse k) :=
    P.oppositeCompression_displacement h hb hn
  have he : e.equivFun (T x) = A *ᵥ e.equivFun x :=
    (LinearMap.toMatrix_mulVec_repr e e T x).symm
  change e.equivFun.symm (A.cramer (e.equivFun (-P.oppositeContractionProjection
    (compactInverse k)))) = T.det • x
  apply e.equivFun.injective
  rw [e.equivFun.apply_symm_apply, ← hx, he, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    map_smul, LinearMap.det_toMatrix]

/-- The opposite weight bounds the square of the norm of the opposite displacement. -/
theorem exists_compactOppositeWeight_mul_norm_sq_sub_one_le :
    ∃ B > (0 : ℝ), ∀ (k : K) {b n : 𝔸ˣ}, R.toUnits (k : G) * b = n →
      b ∈ P.parabolicUnits → n ∈ P.oppositePair.contractUnits →
      P.compactOppositeWeight k * ‖(n : 𝔸) - 1‖ ^ 2 ≤ B := by
  have hcont : Continuous (fun k => ‖P.compactOppositeScaledDisplacement k‖ ^ 2) :=
    P.continuous_compactOppositeScaledDisplacement.norm.pow 2
  let : CompactSpace K := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨k₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨‖P.compactOppositeScaledDisplacement k₀‖ ^ 2 + 1, by positivity, ?_⟩
  intro k b n h hb hn
  have hk : ‖P.compactOppositeScaledDisplacement k‖ ^ 2 ≤
      ‖P.compactOppositeScaledDisplacement k₀‖ ^ 2 := hmax (Set.mem_univ k)
  rw [P.compactOppositeScaledDisplacement_eq_smul k h hb hn, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hk
  exact hk.trans (le_add_of_nonneg_right zero_le_one)

end Langlands.RealReductive.ParabolicPair
