import Langlands.BaseChange.Unitary.SimilitudePrincipalRealScalars
import Langlands.BaseChange.Unitary.SimilitudeRealDiagonal
import Langlands.Global.AdelicCentralPositiveHeightProof

/-! # The real scalar kernel at a finite level -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 600000

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj NNReal NumberField

namespace Langlands.BaseChange.Unitary

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.TraceFormula

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)}

local notation "T" => Gm (Spec (CommRingCat.of k))

/-- The finite level pulled back through a continuous scalar idele map. -/
def SimilitudeTensorLevel.scalarOpenSubgroup (U : SimilitudeTensorLevel k G S)
    (c : Ideles E →ₜ* AdelicGroupPoints k G) : OpenSubgroup (Ideles E) :=
  let f := (finite k G).comp c
  U.finiteOpenSubgroup.comap f.toMonoidHom f.continuous

variable {I : Type} [Fintype I] [Nonempty I] [IsTotallyReal E] {n : ℕ}

/-- An integral relation in the rescaled unit logarithm basis can be realized by a
principal positive scalar with finite coordinates in the level, up to the positive diagonal. -/
theorem similitudeLevelScalarKernel (i : (T).toGrp ⟶ G)
    (U : SimilitudeTensorLevel k G S) (c : Ideles E →ₜ* AdelicGroupPoints k G)
    (e : I ≃ NumberField.InfinitePlace E)
    (coord : InfiniteAdelicGroupPoints k G ≃ₜ*
      (SimilitudeArchScalars I × SimilitudeArchCompact I n))
    (diagonal : Set.range (fun a => coord (infinite k G (positivePointMap k G T i a))) =
      Set.range (fun r : ℝ≥0ˣ => ((fun _ : I => r), (1 : SimilitudeArchCompact I n))))
    (principal : ∀ u, c (principalIntegerUnit E u) ∈ rationalSubgroup k G)
    (real : ∀ u : totallyPositiveIntegerUnits E,
      coord (infinite k G (c (principalIntegerUnit E u.val))) =
        (similitudePositiveUnitCoordinates e u, 1))
    (N : ℕ) (hN : N ≠ 0)
    (powers : ∀ u : (𝓞 E)ˣ, u ^ N ∈ totallyPositiveIntegerUnits E ∧
      principalIntegerUnit E (u ^ N) ∈ U.scalarOpenSubgroup c)
    (x : SimilitudeArchScalars I) (hx : similitudeScalarTorus (similitudeScaledUnitLogBasis e N hN) x = 1) :
    ∃ b : FiniteAdelicGroupPoints k G,
      (∀ v, finiteTensorProjection k G v b ∈ U.level v) ∧
      pair k G (coord.symm (x, 1)) b ∈ positiveRationalSubgroup k G T i := by
  obtain ⟨z, hz⟩ := similitudeScalarTorus_log_of_eq_one _ hx
  choose u hu using exists_unitLog_eq_basis e
  let v : Fin (Fintype.card I - 1) → (𝓞 E)ˣ := fun j => u j ^ N
  let w : (𝓞 E)ˣ := ∏ j, v j ^ z j
  have hw : w ∈ totallyPositiveIntegerUnits E :=
    (totallyPositiveIntegerUnits E).prod_mem fun j _ =>
      (totallyPositiveIntegerUnits E).zpow_mem (powers (u j)).1 (z j)
  let p : totallyPositiveIntegerUnits E := ⟨w, hw⟩
  let y := similitudePositiveUnitCoordinates e p
  have hlog : (similitudeScalarLog y).toAdd = (similitudeScalarLog x).toAdd := by
    rw [similitudeScalarLog_eq_unitLog e w y (similitudePositiveUnitCoordinates_eq_abs e p), hz]
    change similitudeUnitLog e (∏ j, v j ^ z j) = _
    rw [similitudeUnitLog_prod_zpow]
    apply Finset.sum_congr rfl
    intro j _
    change z j • similitudeUnitLog e (u j ^ N) = _
    rw [similitudeUnitLog_pow, hu, similitudeScaledUnitLogBasis_apply, Nat.cast_smul_eq_nsmul]
  obtain ⟨r, hr⟩ := similitudeScalarLog_eq_mul (y := (similitudeScalarLog x).toAdd) rfl
  obtain ⟨s, hs⟩ := similitudeScalarLog_eq_mul hlog
  let t := r * s⁻¹
  have hxy (j : I) : x j = t * y j := by
    rw [hr j, hs j]
    simp only [t, mul_assoc, inv_mul_cancel_left]
  have hdiag : ((fun _ : I => t), (1 : SimilitudeArchCompact I n)) ∈
      Set.range (fun a => coord (infinite k G (positivePointMap k G T i a))) :=
    diagonal.symm ▸ ⟨t, rfl⟩
  obtain ⟨a, ha⟩ := hdiag
  let q := c (principalIntegerUnit E w)
  let d := positivePointMap k G T i a
  change coord (infinite k G d) = _ at ha
  have hq : coord (infinite k G q) = (y, 1) := real p
  have hArch : coord (infinite k G (d * q)) = (x, 1) := by
    rw [map_mul, map_mul, ha, hq]
    exact Prod.ext (funext fun j => (hxy j).symm) (one_mul _)
  have hfin : finite k G (d * q) = finite k G q := by
    rw [map_mul, RepresentationGrowth.finite_positivePointMap k T i isSplitTorus_gm a, one_mul]
  have hlevel : principalIntegerUnit E w ∈ U.scalarOpenSubgroup c := by
    rw [show w = ∏ j, v j ^ z j from rfl, map_prod]
    exact (U.scalarOpenSubgroup c).toSubgroup.prod_mem fun j _ => by
      rw [map_zpow]
      exact (U.scalarOpenSubgroup c).toSubgroup.zpow_mem (powers (u j)).2 (z j)
  refine ⟨finite k G q, (U.mem_finiteOpenSubgroup _).mp hlevel, ?_⟩
  have hcoord : coord.symm (x, 1) = infinite k G (d * q) :=
    coord.injective ((coord.apply_symm_apply _).trans hArch.symm)
  rw [hcoord, ← hfin, pair_projections]
  exact (positiveRationalSubgroup k G T i).mul_mem
    (imageSubgroup_le_positiveRationalSubgroup k G T i ⟨a, a.property, rfl⟩)
    (rationalSubgroup_le_positiveRationalSubgroup k G T i (principal w))

end Langlands.BaseChange.Unitary
