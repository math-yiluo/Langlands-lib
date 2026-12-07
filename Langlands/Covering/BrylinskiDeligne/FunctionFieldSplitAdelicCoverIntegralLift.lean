import Langlands.Covering.BrylinskiDeligne.FunctionFieldSplitAdelicCover
import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverIntegralLift
import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverIntegralSplittingStatementProof

/-! # Integrality of the local covers at almost all places

Let `F` be a function field over a finite field `k` containing a primitive `n`-th root of unity,
`S` a cover of `G(F)` by `K₂(F)` and `L` a family of local data of `S` at the places of `F`.

* `curvePlaceUnits_le_ker_orderHom`: the local units at a place have order zero.
* `integralLiftStatement_of_integralSplitting`: `IntegralLiftStatement` follows from
  `LocalSplitCover.IntegralSplittingStatement`. At a place `v` where the values of `η` at the
  simple coroots of `p` are local units, which is almost every place, the values of the
  base-changed `η` at the simple coroots have order zero, and
  `LocalSplitCover.comap_inl_integralLift_eq_bot_of_eta_mem_ker` applies to the cover of the
  local data at `v`, to the Hilbert symbol with values in `μ_n(F)` and to the identification
  `μ_n(F) ≃ μ_n(F_v)`.
* `integralLiftStatement`: `IntegralLiftStatement` holds, by the proof
  `LocalSplitCover.integralSplittingStatement` of `IntegralSplittingStatement`.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.Global
open Langlands.KazhdanPatterson (kpCurveIntegralRings)
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

attribute [local instance 2000] Langlands.Covering.BrylinskiDeligne.curvePlaceCompletionField
  Langlands.Covering.BrylinskiDeligne.curvePlaceCompletionAlgebra

namespace Langlands.Covering.BrylinskiDeligne.FunctionFieldSplitAdelicCover

open SplitK2Cover SplitAdelicCover

/-- The local units at a place of a function field have order zero. -/
theorem curvePlaceUnits_le_ker_orderHom {k F : Type u} [Field k] [Field F] [Algebra k F]
    [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    (v : AlgebraicCurve.Place k F) :
    curvePlaceUnits v ≤ (LocalTorusCover.orderHom (curvePlaceCompletion v)).ker := fun u hu =>
  LocalTorusCover.mem_ker_orderHom.mpr ((valuationOrder_eq_zero_iff _ u).mpr
    ((Valuation.mem_unitGroup_iff _ _ _).mp hu))

/-- **Integrality of the local covers at almost all places, given the splittings over `K`.**
If every cover of a split group over a nonarchimedean local field with `n` invertible in the
residue field has the splittings over `K` described by `IntegralSplittingStatement`, then for
every function field and every family of local data, almost all integral subgroups of the local
covers meet `μ_n(F)` trivially. -/
theorem integralLiftStatement_of_integralSplitting
    (hS : LocalSplitCover.IntegralSplittingStatement.{u, w}) :
    IntegralLiftStatement.{u, v, w} := by
  intro k F _ _ _ _ _ _ _ n _ hζ G D C _ _ p d π h q CD M Q δ E _ S Ev _ L
  have hη : ∀ᶠ v : AlgebraicCurve.Place k F in cofinite, ∀ j : p.base.support,
      Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom
        (δ.eta (Multiplicative.ofAdd (simpleCorootBasis p j))) ∈
          curvePlaceUnits v :=
    eventually_all.mpr fun j => eventually_units_map_mem_curvePlaceUnits _
  filter_upwards [hη] with v hv
  exact LocalSplitCover.comap_inl_integralLift_eq_bot_of_eta_mem_ker
    (primitiveRoots_curvePlaceCompletion_nonempty hζ v) (L v).cover
    (s := curvePlaceSteinbergSymbol hζ v) (θ := (curvePlaceRootsOfUnityEquiv hζ v).toMonoidHom)
    (fun a b => (curvePlaceRootsOfUnityEquiv hζ v).apply_symm_apply
      (hilbertNormResidue (primitiveRoots_curvePlaceCompletion_nonempty hζ v) a b))
    hS (curvePlaceCompletionResidueField_natCast_ne_zero hζ v)
    (curvePlaceRootsOfUnityEquiv hζ v).injective
    (fun i => by
      rw [BisectorDatum.baseChange_eta_simpleCorootBasis]
      exact curvePlaceUnits_le_ker_orderHom v (hv _))
    (fun t ht => (mem_curvePlaceCompletionIntegers_iff_mem_integer v t).mp ht)
    (curvePlaceUnits_le_ker_orderHom v)

/-- **Integrality of the local covers at almost all places** (Brylinski–Deligne, §10.7). For
every function field over a finite field containing a primitive `n`-th root of unity, every cover
of a split group by `K₂` and every family of local data at the places, almost all integral
subgroups of the local covers meet `μ_n(F)` trivially. -/
theorem integralLiftStatement : IntegralLiftStatement.{u, v, w} :=
  integralLiftStatement_of_integralSplitting LocalSplitCover.integralSplittingStatement

end Langlands.Covering.BrylinskiDeligne.FunctionFieldSplitAdelicCover
