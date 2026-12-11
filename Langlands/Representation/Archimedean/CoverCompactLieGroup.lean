import Langlands.Geometry.Manifold.LocalHomeomorphManifold
import Langlands.Representation.Archimedean.CoverCompactProductDerivative
import Langlands.Representation.Archimedean.CoverLeviRestriction

/-! # Lie group charts on the covered maximal compact subgroup -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup
open scoped ContDiff Manifold

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)

/-- The projection of the compact preimage onto the linear realization of the
maximal compact subgroup. -/
def coverCompactToUnits : R.coverMaximalCompact p →* R.compactToUnits.range :=
  R.compactToUnits.rangeRestrict.comp (subgroupCover p R.maximalCompact)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
@[simp] theorem coe_coverCompactToUnits (k : R.coverMaximalCompact p) :
    (R.coverCompactToUnits p k : 𝔸ˣ) = R.toUnits (p k) := rfl

omit [IsTopologicalGroup E] in
theorem isLocalHomeomorph_coverCompactToUnits (hp : IsFiniteCentralCover p) :
    IsLocalHomeomorph (R.coverCompactToUnits p) := by
  have h : IsLocalHomeomorph R.compactToUnits.rangeRestrict :=
    (rangeHomeomorph R.isClosedEmbedding_compactToUnits).toHomeomorph.isLocalHomeomorph
  exact h.comp (hp.subgroupCover R.maximalCompact).isLocalHomeomorph

private theorem isExpLieAlgebra_compactRange :
    IsExpLieAlgebra R.compactToUnits.range R.compactLieAlgebra :=
  isExpLieAlgebra_of_isClosed _ R.isClosed_compactToUnits_range

/-- Exponential charts on the linear realization of the maximal compact
subgroup. -/
@[instance_reducible]
def compactRangeChartedSpace : ChartedSpace R.compactLieAlgebra R.compactToUnits.range :=
  R.isExpLieAlgebra_compactRange.chartedSpace

/-- Lift the exponential charts through the projection of the compact
preimage. -/
@[instance_reducible]
def coverCompactChartedSpace (hp : IsFiniteCentralCover p) :
    ChartedSpace R.compactLieAlgebra (R.coverMaximalCompact p) :=
  letI := R.compactRangeChartedSpace
  (R.isLocalHomeomorph_coverCompactToUnits p hp).liftedChartedSpace

theorem lieGroup_coverMaximalCompact (hp : IsFiniteCentralCover p) :
    letI := R.coverCompactChartedSpace p hp
    LieGroup 𝓘(ℝ, R.compactLieAlgebra) ∞ (R.coverMaximalCompact p) := by
  let := R.compactRangeChartedSpace
  let := R.isExpLieAlgebra_compactRange.lieGroup ∞
  exact (R.coverCompactToUnits p).lieGroup_liftedChartedSpace
    (R.isLocalHomeomorph_coverCompactToUnits p hp) 𝓘(ℝ, R.compactLieAlgebra)

/-- The given compact one-parameter subgroups are smooth for the lifted
charts. -/
theorem contMDiff_compactOneParameter (hp : IsFiniteCentralCover p) (X : R.realKAlgebra) :
    letI := R.coverCompactChartedSpace p hp
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, R.compactLieAlgebra) ∞
      (fun t : ℝ => R.compactOneParameter p X (Multiplicative.ofAdd t)) := by
  let := R.compactRangeChartedSpace
  let := R.coverCompactChartedSpace p hp
  let γ (t : ℝ) := R.compactOneParameter p X (Multiplicative.ofAdd t)
  have hγ : Continuous γ := (R.continuous_compactOneParameter p hp X).comp continuous_ofAdd
  have hproj (t : ℝ) : R.coverCompactToUnits p (γ t) =
      R.isExpLieAlgebra_compactRange.expG (t • R.compactLieAlgebraLinearEquiv X) := by
    apply Subtype.ext
    apply Units.ext
    rw [R.coe_coverCompactToUnits]
    change (R.toUnits (p (R.compactOneParameter p X (Multiplicative.ofAdd t) : E)) : 𝔸) = _
    rw [R.coe_compactOneParameter p hp, R.coverOneParameter_apply p hp, R.project_coverExp p hp,
      R.coe_toUnits_exp, IsExpLieAlgebra.coe_expG, Submodule.coe_smul, Submodule.coe_smul,
      R.coe_compactLieAlgebraLinearEquiv]
  intro t
  apply ((R.isLocalHomeomorph_coverCompactToUnits p hp).contMDiffAt_liftedChartedSpace_iff
    𝓘(ℝ, R.compactLieAlgebra) 𝓘(ℝ) (hγ.continuousAt (x := t))).mpr
  have hs : ContDiff ℝ ∞ (fun u : ℝ => u • R.compactLieAlgebraLinearEquiv X) :=
    contDiff_id.smul contDiff_const
  have he : (R.coverCompactToUnits p) ∘ γ =
      fun u : ℝ => R.isExpLieAlgebra_compactRange.expG
        (u • R.compactLieAlgebraLinearEquiv X) := funext hproj
  rw [he]
  exact (R.isExpLieAlgebra_compactRange.contMDiff_expG_comp hs).contMDiffAt

end Langlands.RealReductive.RealReductiveGroup
