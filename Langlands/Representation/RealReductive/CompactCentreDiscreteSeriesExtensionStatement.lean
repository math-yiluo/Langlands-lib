import Langlands.Representation.RealReductive.CompactCentreDerivedRestriction

/-! # Extending discrete series through a compact central product -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A derived discrete series extends on the same Hilbert space when the prescribed
torus character agrees with its central action on the overlap. -/
def CompactCentreDiscreteSeriesExtensionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P : CompactCentreDerivedProduct R) (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (C : P.CartanData 𝔱),
    let B := P.derivedGroup.compactCartanSubgroup C.cartan
    let T := centreIdentityComponent G
    ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      [MeasurableSpace P.derivedGroup.zeroGroup] [BorelSpace P.derivedGroup.zeroGroup]
      [MeasurableSpace T] [BorelSpace T]
      (μ : Measure R.zeroGroup) (ν : Measure P.derivedGroup.zeroGroup) (τ : Measure T),
    IsProbabilityMeasure τ → (ν.prod τ).map P.zeroGroupMultiplication = μ →
    ∀ (σ : HilbertRepresentation.{v, w} (commutator G)),
    σ.IsIrreducible → IsDiscreteSeries P.derivedGroup σ ν →
    ∀ (hZ : Subgroup.center (commutator G) ≤ B) (ξ : B →* ℂˣ) (χ : T →* ℂˣ),
    Continuous χ →
    (∀ (d : B) (z : T), ((d : commutator G) : G) = (z : G) → ξ d = χ z) →
    (∀ (z : Subgroup.center (commutator G)) (x : σ.Space),
      σ.action (z : commutator G) x = (ξ ⟨z, hZ z.property⟩ : ℂ) • x) →
    ∃ π : HilbertRepresentation.{v, w} G,
      π.IsIrreducible ∧ IsDiscreteSeries R π μ ∧ π.restrict (commutator G) = σ ∧
      ∀ (z : T) (x : π.Space), π.action (z : G) x = (χ z : ℂ) • x

end Langlands.RealReductive
