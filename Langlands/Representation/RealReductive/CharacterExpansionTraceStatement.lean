import Langlands.Representation.RealReductive.CharacterExpansionData
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.IntegratedOperator

/-!
# Character expansion and trace identities

One finite family of basic representations and integer coefficients gives
the expansion in the Grothendieck group and the trace identities on both
smooth test spaces.
-/

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped BigOperators Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Expansion of an irreducible admissible Hilbert representation into basic
representations of the same central and infinitesimal characters. The same
coefficients give the traces on ordinary and covariant tests. -/
def CharacterExpansionTraceStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  R.IsConnectedRealPoints →
  ∀ (χ : R.splitComponent →* ℂˣ) (ωZ : Subgroup.center G →* ℂˣ)
    (π : HilbertRepresentation.{v, max v w} G),
    π.IsIrreducible → IsAdmissibleLC π.action R.maximalCompact →
    HasCentralCharacter R (linearRepresentation π.action) ωZ →
    (∀ (z : Subgroup.center G) (hz : z.val ∈ R.splitComponent), ωZ z = (χ ⟨z.val, hz⟩)⁻¹) →
    ∃ (n : ℕ) (a : Fin n → ℤ) (P : Fin n → ParabolicPair R)
      (δ : ∀ j, HilbertRepresentation.{v, w} (P j).zeroLeviSubgroup)
      (ν : ∀ j, (P j).ComplexDual) (ξ : R.envelopingCenter →ₐ[ℂ] ℂ)
      (X : FiniteLengthHarishChandraModule.{u, v, max v w} R)
      (Y : Fin n → FiniteLengthHarishChandraModule.{u, v, max v w} R),
      let πj := fun j => (P j).normalizedInduction (δ j) (ν j)
      let HasExpansionOn := fun (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
          (μ : Measure H) (f : G → ℂ) =>
        ∃ (t : ℂ) (tj : Fin n → ℂ),
          HasTraceOn π.action H μ f t ∧
          (∀ j, HasTraceOn (πj j).action H μ f (tj j)) ∧ t = ∑ j, a j • tj j
      X.val.IsOfHilbertRepresentation π ∧ X.val.HasInfinitesimalCharacter ξ ∧
      (∀ j, (P j).IsBasicData (δ j) (ν j) ∧ (Y j).val.IsOfHilbertRepresentation (πj j) ∧
        (Y j).val.HasInfinitesimalCharacter ξ ∧
        HasCentralCharacter R (linearRepresentation (πj j).action) ωZ) ∧
      grothendieckGroup.ofObject R X = (∑ j, a j • grothendieckGroup.ofObject R (Y j)) ∧
      (∀ (μ : Measure (⊤ : Subgroup G)), μ.IsHaarMeasure →
        ∀ (f : G → ℂ), (letI := moduleNormedRing 𝔸
          letI := moduleNormedAlgebra 𝔸
          letI := R.expChartedSpace
          ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) → HasCompactSupport f →
        HasExpansionOn (⊤ : Subgroup G) μ f) ∧
      (∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
        ∀ f : TestFunction R χ, HasExpansionOn R.zeroGroup μ f)

end Langlands.RealReductive
