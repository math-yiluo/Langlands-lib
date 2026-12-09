import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.TemperedXi
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! # Spherical \(L^p\) integrability and its consequence for dominated coefficients -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The elementary spherical function on the zero group belongs to `L^p` for every
finite real exponent `p > 2`. The group and Haar measure have the same scope as in
`TemperedLpXiStatement`. This is the zero-group form of Knapp (1986), (7.48). -/
def SphericalXiLpStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsInnerType →
      ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup),
        μ.IsHaarMeasure → ∀ (d : R.IwasawaCoordinates) (p : ℝ), 2 < p →
          MemLp (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi d (g : G))
            (ENNReal.ofReal p) μ

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {π : HilbertRepresentation.{v, w} G} {d : R.IwasawaCoordinates}
  {μ : Measure R.zeroGroup}

/-- The `Ξ` bound implies `L^p` membership at each exponent for which `Ξ` is in `L^p`. -/
theorem IsTemperedXi.hasLpCoefficients (h : IsTemperedXi R π d) {p : ℝ≥0∞}
    (hXi : MemLp (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi d (g : G)) p μ) :
    HasLpCoefficients R π μ p := by
  intro v hv w hw
  obtain ⟨C, _, hbound⟩ := h.exists_nonneg_norm_coefficient_le hv hw
  apply hXi.of_le_mul (continuous_coefficient R π v w).aestronglyMeasurable
  exact ae_of_all μ fun g => by
    rw [Real.norm_eq_abs, abs_of_pos (RealReductiveGroup.sphericalXi_pos d (g : G))]
    exact hbound g

/-- Integrability of `Ξ` at every exponent `p > 2` gives the implication from the `Ξ`
form of temperedness to the `L^{2+ε}` form for every Hilbert representation. -/
theorem IsTemperedXi.isTempered_of_memLp (h : IsTemperedXi R π d)
    (hXi : ∀ p : ℝ, 2 < p →
      MemLp (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi d (g : G))
        (ENNReal.ofReal p) μ) : IsTempered R π μ :=
  ⟨h.isUnitaryOnZeroGroup, fun p hp => h.hasLpCoefficients (hXi p hp)⟩

theorem IsTemperedXi.isTempered_of_sphericalXiLp (h : IsTemperedXi R π d)
    (hLp : SphericalXiLpStatement.{u, v}) (hR : R.IsInnerType) (hμ : μ.IsHaarMeasure) :
    IsTempered R π μ :=
  h.isTempered_of_memLp (hLp 𝔸 G R hR μ hμ d)

end Langlands.RealReductive
