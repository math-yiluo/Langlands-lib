import Langlands.Representation.RealReductive.CompactCentreDerivedRestriction
import Langlands.Representation.RealReductive.RegularCharacter

/-! # Regular character extension through a compact central product -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- When the central torus acts by a continuous scalar character, a regular character
of the derived restriction yields a regular character of the ambient action. -/
def CompactCentreCharacterExtensionStatement (P : CompactCentreDerivedProduct R) : Prop :=
  ∀ [MeasurableSpace P.derivedGroup.zeroGroup] [BorelSpace P.derivedGroup.zeroGroup]
    {ν : Measure P.derivedGroup.zeroGroup} [ν.IsHaarMeasure]
    [MeasurableSpace (centreIdentityComponent G)] [BorelSpace (centreIdentityComponent G)]
    {τ : Measure (centreIdentityComponent G)} [τ.IsHaarMeasure] [IsProbabilityMeasure τ]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {π : HilbertRepresentation.{v, w} G} {χ : centreIdentityComponent G →* ℂˣ}
    {ΘD : P.derivedGroup.zeroGroup → ℂ},
    (ν.prod τ).map P.zeroGroupMultiplication = μ →
    IsRegularCharacterFunction (π.restrict (commutator G))
      (1 : P.derivedGroup.splitComponent →* ℂˣ) ν ΘD →
    Continuous χ →
    (∀ (z : centreIdentityComponent G) (x : π.Space), π.action (z : G) x = (χ z : ℂ) • x) →
    ∃ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction π (1 : R.splitComponent →* ℂˣ) μ Θ ∧
      ∀ (d : P.derivedGroup.zeroGroup) (z : centreIdentityComponent G),
        P.derivedGroup.IsRegular (d : commutator G) →
        Θ (P.zeroGroupMultiplication (d, z)) = (χ z : ℂ) * ΘD d

end Langlands.RealReductive
