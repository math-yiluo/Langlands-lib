import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.MaximalCompactProof
import Langlands.Representation.RealReductive.SphericalFunctionProduct
import Langlands.Representation.RealReductive.TemperedXiIntegrability
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Temperedness when the zero group is compact -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The elementary spherical function restricts to the constant one on a compact zero group. -/
def SphericalXiCompactZeroGroupStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    CompactSpace R.zeroGroup →
      ∀ (d : R.IwasawaCoordinates) (g : R.zeroGroup),
        RealReductiveGroup.sphericalXi d (g : G) = 1

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} [CompactSpace R.zeroGroup]

theorem RealReductiveGroup.zeroGroup_eq_maximalCompact :
    R.zeroGroup = R.maximalCompact := by
  have hcompact : IsCompact (R.zeroGroup : Set G) :=
    isCompact_iff_compactSpace.mpr inferInstance
  exact R.isMaximalCompact.2 _ hcompact R.maximalCompact_le_zeroGroup

theorem RealReductiveGroup.sphericalXi_eq_one_of_compact_zeroGroup
    (d : R.IwasawaCoordinates) (g : R.zeroGroup) : sphericalXi d (g : G) = 1 := by
  have hg : (g : G) ∈ R.maximalCompact := (le_of_eq R.zeroGroup_eq_maximalCompact) g.property
  simpa only [one_mul, sphericalXi_one] using sphericalXi_mul_compact d 1 ⟨g, hg⟩

theorem sphericalXiCompactZeroGroup : SphericalXiCompactZeroGroupStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hcompact d g
  let := hcompact
  exact R.sphericalXi_eq_one_of_compact_zeroGroup d g

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [IsFiniteMeasureOnCompacts μ]

theorem RealReductiveGroup.memLp_sphericalXi_of_compact_zeroGroup
    (d : R.IwasawaCoordinates) (p : ℝ≥0∞) :
    MemLp (fun g : R.zeroGroup => sphericalXi d (g : G)) p μ :=
  ((continuous_sphericalXi d).comp continuous_subtype_val).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem isTempered_iff_isTemperedXi_of_compact_zeroGroup
    (d : R.IwasawaCoordinates) (π : HilbertRepresentation.{v, w} G) :
    IsTempered R π μ ↔ IsTemperedXi R π d := by
  constructor
  · intro h
    refine ⟨h.1, fun v _ w _ => ⟨‖v‖ * ‖w‖, fun g => ?_⟩⟩
    rw [R.sphericalXi_eq_one_of_compact_zeroGroup d g, mul_one]
    exact h.1.norm_coefficient_le g v w
  · intro h
    exact h.isTempered_of_memLp fun p _ => R.memLp_sphericalXi_of_compact_zeroGroup d _

end Langlands.RealReductive
