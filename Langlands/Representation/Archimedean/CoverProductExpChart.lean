import Langlands.Representation.Archimedean.FiniteCoverExponential
import Langlands.Representation.RealReductive.ProductExpChart

/-! # Products of lifted exponentials -/

set_option autoImplicit false

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G)
  {n : ℕ}

/-- Multiply the lifted exponential factors in their basis order. -/
def coverProductChart (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) : E :=
  (List.ofFn fun i => R.coverExp p (s i • Y i)).prod

variable (hp : IsFiniteCentralCover p)

include hp in
theorem coverProductChart_zero (Y : Fin n → R.lieAlgebra) : R.coverProductChart p Y 0 = 1 := by
  simp [coverProductChart, R.coverExp_zero p hp, List.ofFn_const]

include hp in
theorem continuous_coverProductChart (Y : Fin n → R.lieAlgebra) :
    Continuous (R.coverProductChart p Y) := by
  change Continuous (fun s : Fin n → ℝ => (List.ofFn fun i => R.coverExp p (s i • Y i)).prod)
  simpa only [List.map_ofFn, comp_def, id_eq] using
    (continuous_list_prod (f := fun (i : Fin n) (s : Fin n → ℝ) => R.coverExp p (s i • Y i))
      (List.ofFn id) fun i _ =>
        (R.continuous_coverExp p hp).comp ((continuous_apply i).smul continuous_const))

include hp in
theorem project_coverProductChart (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) :
    p (R.coverProductChart p Y s) = R.productChart Y s := by
  simp only [coverProductChart, productChart, chartFactors, map_list_prod, List.map_ofFn,
    comp_def, R.project_coverExp p hp]

include hp in
/-- Varying one coordinate multiplies the lifted product on the right by a
lifted exponential in the direction determined by the projected tail. -/
theorem coverProductChart_update (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ)
    (j : Fin n) (t : ℝ) :
    R.coverProductChart p Y (Function.update s j t) =
      R.coverProductChart p Y s * R.coverExp p ((t - s j) • R.adjoint (R.chartTail Y s j)⁻¹ (Y j)) := by
  let X := R.adjoint (R.chartTail Y s j)⁻¹ (Y j)
  let l (u : ℝ) := R.coverProductChart p Y (Function.update s j u)
  let r (u : ℝ) := R.coverProductChart p Y s * R.coverExp p ((u - s j) • X)
  have hl : Continuous l := (R.continuous_coverProductChart p hp Y).comp
    (continuous_const.update j continuous_id)
  have hr : Continuous r := continuous_const.mul
    ((R.continuous_coverExp p hp).comp ((continuous_id.sub continuous_const).smul continuous_const))
  have hproj : (p : E → G) ∘ l = p ∘ r := by
    funext u
    simp only [l, r, comp_def, map_mul, R.project_coverProductChart p hp, R.project_coverExp p hp]
    rw [← R.productChart_update_add Y s j (u - s j), add_comm (s j), sub_add_cancel]
  have hbase : l (s j) = r (s j) := by
    simp only [l, r, Function.update_eq_self, sub_self, zero_smul, R.coverExp_zero p hp, mul_one]
  exact congrFun (hp.isCoveringMap.eq_of_comp_eq hl hr hproj (s j) hbase) t

end Langlands.RealReductive.RealReductiveGroup
