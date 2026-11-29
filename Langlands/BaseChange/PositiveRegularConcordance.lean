import Langlands.BaseChange.EllipticTwistRigidity
import Langlands.BaseChange.RegularConcordanceCalibration
import Langlands.BaseChange.RegularTransfer

/-! # Nonnegative ordinary tests in regular concordant pairs -/

noncomputable section

open MeasureTheory Topology
open scoped ComplexOrder

namespace Langlands.BaseChange

open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.QuotientIntegration
open Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

/-- A regular norm admits concordant regular tests with a nonnegative real
ordinary factor that is one at the given norm, with controlled ordinary support. -/
def PositiveRegularConcordanceStatement : Prop :=
  ∀ (Lower : Type u) [Field Lower] [ValuativeRel Lower] [TopologicalSpace Lower]
    [IsNonarchimedeanLocalField Lower] [CharZero Lower]
    (Upper : Type v) [CommRing Upper] [Algebra Lower Upper] [TopologicalSpace Upper]
    [IsTopologicalRing Upper] [IsModuleTopology Lower Upper]
    (sigma : Upper ≃ₐ[Lower] Upper) (degree rank : ℕ), IsCyclicAlgebra sigma degree →
    letI : MeasurableSpace (GeneralLinear rank Lower) := borel _
    letI : MeasurableSpace (GeneralLinear rank Upper) := borel _
    letI : BorelSpace (GeneralLinear rank Lower) := ⟨rfl⟩
    letI : BorelSpace (GeneralLinear rank Upper) := ⟨rfl⟩
    ∀ (lowerHaar : Measure (GeneralLinear rank Lower)) [lowerHaar.IsHaarMeasure]
      (upperHaar : Measure (GeneralLinear rank Upper)) [upperHaar.IsHaarMeasure]
      (element : GeneralLinear rank Lower), IsRegularSemisimple element → IsNorm sigma degree element →
      ∀ neighborhood ∈ nhds element,
        ∃ (upperTest : SchwartzBruhat (GeneralLinear rank Upper))
          (lowerTest : SchwartzBruhat (GeneralLinear rank Lower)),
          IsSigmaRegularSupported sigma degree upperTest ∧ IsRegularSupported lowerTest ∧
          tsupport (lowerTest : GeneralLinear rank Lower → ℂ) ⊆ neighborhood ∧
          lowerTest element = 1 ∧ (∀ point, 0 ≤ lowerTest point) ∧
          AreConcordant sigma degree lowerHaar upperHaar upperTest lowerTest ∧
          ∀ (centralizerHaar : Measure (glCentralizer element)) [centralizerHaar.IsHaarMeasure]
            [centralizerHaar.IsMulRightInvariant] (quotient : Measure (LeftQuotient (glCentralizer element))),
            IsCompatible (glCentralizer element) lowerHaar centralizerHaar quotient →
            0 < orbitalIntegral element quotient lowerTest

set_option maxHeartbeats 1800000 in
theorem positiveRegularConcordance : PositiveRegularConcordanceStatement.{u, v} := by
  intro Lower _ _ _ _ _ Upper _ _ _ _ _ sigma degree rank hCyclic lowerHaar hLowerHaar upperHaar _
    element hRegular hNorm neighborhood hNeighborhood
  let : MeasurableSpace (GeneralLinear rank Lower) := borel _
  let : MeasurableSpace (GeneralLinear rank Upper) := borel _
  let : BorelSpace (GeneralLinear rank Lower) := ⟨rfl⟩
  let : BorelSpace (GeneralLinear rank Upper) := ⟨rfl⟩
  let norms : Set (GeneralLinear rank Lower) :=
    {point | IsRegularSemisimple point ∧ IsNorm sigma degree point}
  have hOpen : IsOpen norms := ((normNeighbourhood Lower rank).2 Upper sigma degree hCyclic).2
  obtain ⟨_, lowerTest, _, _, hSupport, hValue, _, _⟩ :=
    regularConcordanceCalibration regularTransfer Lower Upper sigma degree rank hCyclic
      lowerHaar upperHaar element hRegular hNorm (neighborhood ∩ norms)
      (Filter.inter_mem hNeighborhood (hOpen.mem_nhds ⟨hRegular, hNorm⟩))
  let positive : SchwartzBruhat (GeneralLinear rank Lower) :=
    ⟨fun point => Complex.ofReal ‖lowerTest point‖,
      lowerTest.property.1.comp (fun value : ℂ => Complex.ofReal ‖value‖),
      lowerTest.hasCompactSupport.comp_left (g := fun value : ℂ => Complex.ofReal ‖value‖) (by simp)⟩
  have hSameSupport : Function.support (positive : GeneralLinear rank Lower → ℂ) =
      Function.support (lowerTest : GeneralLinear rank Lower → ℂ) := by
    ext point
    change (Complex.ofReal ‖lowerTest point‖ ≠ 0) ↔ lowerTest point ≠ 0
    exact not_congr (Complex.ofReal_eq_zero.trans norm_eq_zero)
  have hPositiveSupport : tsupport (positive : GeneralLinear rank Lower → ℂ) ⊆
      neighborhood ∩ norms := by
    rw [tsupport, hSameSupport]
    exact hSupport
  have hPositiveRegular : IsRegularSupported positive := by
    intro point hPoint
    exact (hPositiveSupport (subset_tsupport _ hPoint)).2.1
  have hVanish : VanishesOffNorms sigma degree lowerHaar positive :=
    vanishesOffNorms_of_isNorm_support hCyclic lowerHaar
      (fun point hPoint => (hPositiveSupport (subset_tsupport _ hPoint)).2.2)
  obtain ⟨upperTest, hUpperRegular, hMatch⟩ :=
    (regularTransfer Lower Upper sigma degree rank hCyclic lowerHaar upperHaar).2
      positive hPositiveRegular hVanish
  have hPositiveValue : positive element = 1 := by
    change Complex.ofReal ‖lowerTest element‖ = 1
    simp only [hValue, norm_one, Complex.ofReal_one]
  have hNonnegative (point : GeneralLinear rank Lower) : 0 ≤ positive point :=
    Complex.zero_le_real.mpr (norm_nonneg _)
  refine ⟨upperTest, positive, hUpperRegular, hPositiveRegular, fun _ h => (hPositiveSupport h).1,
    hPositiveValue, hNonnegative, hMatch, ?_⟩
  intro centralizerHaar _ _ quotient hCompatible
  apply orbitalIntegralPositivity Lower rank lowerHaar hLowerHaar positive element hRegular
    hNonnegative ?_ centralizerHaar quotient hCompatible
  rw [hPositiveValue]
  exact zero_lt_one

end Langlands.BaseChange
