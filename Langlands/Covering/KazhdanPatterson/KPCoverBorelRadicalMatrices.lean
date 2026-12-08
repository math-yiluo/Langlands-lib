import Langlands.Covering.BorelWeylFactorization
import Langlands.Covering.KazhdanPatterson.KPCoverBorelParameters

/-! # Matrix coordinates on the radical of the standard Borel -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology
open Langlands.GeneralLinear Langlands.Global Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Covering.GenuineAutomorphic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

variable (K : Type u) [Field K] (r : ℕ)

local notation "G" => kpLinearScheme K r
local notation "𝕜" => CommRingCat.of K
local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "uStd" => StandardParabolicFamily.iU (family K r) (kpBorelIndex K r)
local notation "W" => SubgroupFunctor.range (uStd ≫ pStd)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

/-- The points of the standard Borel radical over a `K`-algebra are upper unitriangular matrices,
with all strict upper entries allowed. -/
def kpStandardBorelRadicalMatrixEquiv (S : CommAlgCat 𝕜) :
    ↥((W).carrier ((algSpec 𝕜).obj (Opposite.op S))) ≃* FullUpper S r := by
  let e := affinePointsEquiv (Fin r) 𝕜 S
  let U := (W).carrier ((algSpec 𝕜).obj (Opposite.op S))
  have h (x : (G).affinePoints S) : x ∈ U ↔ e x ∈ upperUnipotent r S :=
    (mem_range_iU_comp_p_blockIndex_iff (BlockShape.singletons r) S x).trans
      (by rw [BlockShape.singletons_unipotentSubgroup])
  let eU : U ≃* upperUnipotent r S :=
    { toFun := fun x => ⟨e x.val, (h x.val).mp x.property⟩
      invFun := fun x => ⟨e.symm x.val, (h _).mpr (by simpa only [e.apply_symm_apply] using x.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      map_mul' := fun x y => Subtype.ext (map_mul e x.val y.val) }
  exact eU.trans (fullUpperEquiv (R := S) (r := r)).symm

@[simp]
theorem kpStandardBorelRadicalMatrixEquiv_val (S : CommAlgCat 𝕜)
    (x : (W).carrier ((algSpec 𝕜).obj (Opposite.op S))) :
    (kpStandardBorelRadicalMatrixEquiv K r S x).val.val =
      affinePointsEquiv (Fin r) 𝕜 S x.val := rfl

variable [NumberField K]

/-- The adelic radical comparison is a topological group isomorphism for the subgroup
topologies. -/
def kpStandardBorelRadicalMatrixHomeomorph :
    AdelicSubgroupPoints.adelicPoints K G W ≃ₜ* FullUpper (Adeles K) r where
  toMulEquiv := kpStandardBorelRadicalMatrixEquiv K r (CommAlgCat.of K (Adeles K))
  continuous_toFun :=
    (((GeneralLinearGroupPoints.adelicHomeomorph K r).continuous.comp
      continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((GeneralLinearGroupPoints.adelicHomeomorph K r).symm.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem kpStandardBorelRadicalMatrixHomeomorph_rational
    (x : AdelicSubgroupPoints.rationalPoints K G W) :
    kpStandardBorelRadicalMatrixHomeomorph K r (AdelicSubgroupPoints.rational K G W x) =
      rationalPatternHom K fullUpperPattern fullUpperTransitive
        (kpStandardBorelRadicalMatrixEquiv K r (CommAlgCat.of K K) x) := by
  apply Subtype.ext
  apply Subtype.ext
  exact GeneralLinearGroupPoints.adelicEquiv_rational K r x.val

/-- The embedded rational radical becomes the principal rational subgroup of the full
upper pattern. -/
theorem kpStandardBorelRadicalMatrixHomeomorph_mem_rational_iff
    (x : AdelicSubgroupPoints.adelicPoints K G W) :
    kpStandardBorelRadicalMatrixHomeomorph K r x ∈
        rationalPatternSubgroup K fullUpperPattern fullUpperTransitive ↔
      x ∈ AdelicSubgroupPoints.rationalSubgroup K G W := by
  let e := kpStandardBorelRadicalMatrixEquiv K r (CommAlgCat.of K K)
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, (kpStandardBorelRadicalMatrixHomeomorph K r).injective ?_⟩
    rw [kpStandardBorelRadicalMatrixHomeomorph_rational, e.apply_symm_apply, hy]
  · rintro ⟨y, rfl⟩
    exact ⟨e y, (kpStandardBorelRadicalMatrixHomeomorph_rational K r y).symm⟩

end Langlands.KazhdanPatterson
