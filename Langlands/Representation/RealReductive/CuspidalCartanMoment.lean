import Langlands.Representation.RealReductive.Schwartz
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.ParabolicSubgroups
import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

open MeasureTheory

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G)

/-- A Schwartz function on the full group with vanishing translated constant terms. -/
def IsFullGroupCuspForm (f : G → ℂ) : Prop :=
  R.zeroGroup = ⊤ ∧
  (∃ d : R.IwasawaCoordinates, schwartzSpace d (fun x => f (x : G))) ∧
  ∀ (P : ParabolicPair R), P.nilradical ≠ ⊥ →
  ∀ (x y : G) [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (ν : Measure P.nilradicalSubgroup), ν.IsHaarMeasure →
    Integrable (fun n : P.nilradicalSubgroup => f (x * (n : G) * y)) ν ∧
    (∫ n : P.nilradicalSubgroup, f (x * (n : G) * y) ∂ν) = 0

/-- The elliptic moment using full conjugation measure, without a Weyl order divisor. -/
def cartanMoment (h : R.zeroGroup = ⊤) (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    [MeasurableSpace R.zeroGroup] [MeasurableSpace (R.compactCartanSubgroup 𝔱)]
    (μ : Measure R.zeroGroup) (τ : Measure (R.compactCartanSubgroup 𝔱))
    (f : G → ℂ) (Θ : R.zeroGroup → ℂ) : ℂ :=
  ∫ t in {t : R.compactCartanSubgroup 𝔱 | R.IsRegular (t : G)},
    (|R.weylDiscriminant (t : G)| : ℝ) * Θ ((R.fullSliceEquiv h).symm (t : G)) *
      (∫ x : R.zeroGroup, f ((x : G)⁻¹ * (t : G) * (x : G)) ∂μ) ∂τ

end RealReductiveGroup

end Langlands.RealReductive
