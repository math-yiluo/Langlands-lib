import Langlands.Representation.RealReductive.CharacterExpansionData
import Langlands.Representation.RealReductive.GlobalCharacterStatement

/-! # Evaluation of a Grothendieck group identity on ordinary and covariant tests -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped BigOperators Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An integral relation in a single central character gives trace relations on the full
    group and the zero group for admissible realizations with bounded multiplicities. -/
def GrothendieckTraceExpansionStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  R.IsInnerType →
  ∀ (χ : R.splitComponent →* ℂˣ) (ωZ : Subgroup.center G →* ℂˣ)
    (π : HilbertRepresentation.{v, max v w} G),
    π.IsIrreducible → IsAdmissibleLC π.action R.maximalCompact →
    HasCentralCharacter R (linearRepresentation π.action) ωZ →
    (∀ (z : Subgroup.center G) (hz : z.val ∈ R.splitComponent), ωZ z = (χ ⟨z.val, hz⟩)⁻¹) →
    ∀ (n : ℕ) (a : Fin n → ℤ) (πj : Fin n → HilbertRepresentation.{v, max v w} G)
      (X : FiniteLengthHarishChandraModule.{u, v, max v w} R)
      (Y : Fin n → FiniteLengthHarishChandraModule.{u, v, max v w} R),
      X.val.IsOfHilbertRepresentation π →
      (∀ j, (Y j).val.IsOfHilbertRepresentation (πj j) ∧
        IsAdmissibleLC (πj j).action R.maximalCompact ∧
        (∃ C, HasKTypeMultiplicityBound R (πj j) C) ∧
        HasCentralCharacter R (linearRepresentation (πj j).action) ωZ) →
      grothendieckGroup.ofObject R X = (∑ j, a j • grothendieckGroup.ofObject R (Y j)) →
      let HasExpansionOn := fun (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
          (μ : Measure H) (f : G → ℂ) =>
        ∃ (t : ℂ) (tj : Fin n → ℂ),
          HasTraceOn π.action H μ f t ∧
          (∀ j, HasTraceOn (πj j).action H μ f (tj j)) ∧ t = ∑ j, a j • tj j
      (∀ (μ : Measure (⊤ : Subgroup G)), μ.IsHaarMeasure →
        ∀ (f : G → ℂ), (letI := moduleNormedRing 𝔸
          letI := moduleNormedAlgebra 𝔸
          letI := R.expChartedSpace
          ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) → HasCompactSupport f →
        HasExpansionOn (⊤ : Subgroup G) μ f) ∧
      (∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
        ∀ f : TestFunction R χ, HasExpansionOn R.zeroGroup μ f)

end Langlands.RealReductive
