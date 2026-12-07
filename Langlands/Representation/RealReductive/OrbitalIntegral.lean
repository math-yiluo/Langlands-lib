import Langlands.Representation.RealReductive.SplitComponent
import Langlands.TraceFormula.TwistedOrbital
import Mathlib.LinearAlgebra.Semisimple

/-!
# Semisimple elements and ordinary orbital integrals

The left regular representation of the ambient algebra defines semisimplicity.
Ordinary orbital integrals on `⁰G` use the quotient measure supplied with the
centralizer Haar measure. See Harish-Chandra (1966), Theorem 6 and Lemma 28.
-/

noncomputable section

open Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory MeasureTheory.Measure

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Semisimplicity in the left regular realization of `𝔸ˣ` on the real vector space `𝔸`. -/
def RealReductiveGroup.IsSemisimple (R : RealReductiveGroup 𝔸 G) (γ : G) : Prop :=
  Module.End.IsSemisimple (LinearMap.mulLeft ℝ (R.toUnits γ : 𝔸))

variable {R : RealReductiveGroup 𝔸 G}

local notation "Z₀" => twistedCentralizer (MonoidHom.id R.zeroGroup)

/-- The Borel measurable structure on `⁰G`. -/
scoped instance zeroGroupMeasurableSpace : MeasurableSpace R.zeroGroup := borel _

scoped instance zeroGroupBorelSpace : BorelSpace R.zeroGroup := ⟨rfl⟩

/-- The Borel measurable structure for the quotient topology on the centralizer's left cosets. -/
scoped instance orbitalQuotientMeasurableSpace (γ : R.zeroGroup) :
    MeasurableSpace (LeftQuotient (Z₀ γ)) := borel _

scoped instance orbitalQuotientBorelSpace (γ : R.zeroGroup) :
    BorelSpace (LeftQuotient (Z₀ γ)) := ⟨rfl⟩

/-- A right-invariant Haar measure on the centralizer of `γ` in `⁰G` and a compatible
measure on the left coset space for the given ambient measure `μ`. -/
structure OrbitalMeasureData (μ : Measure R.zeroGroup) (γ : R.zeroGroup) where
  /-- The Haar measure on the centralizer. -/
  centralizer : Measure (Z₀ γ)
  [haar : IsHaarMeasure centralizer]
  [rightInvariant : IsMulRightInvariant centralizer]
  /-- The measure on the left cosets of the centralizer. -/
  quotient : Measure (LeftQuotient (Z₀ γ))
  compatible : IsCompatible (Z₀ γ) μ centralizer quotient

/-- The orbital integral `∫ f(x⁻¹ γ x) dν(ẋ)`, with `ν` from the supplied measure data. -/
def orbitalIntegralOn {μ : Measure R.zeroGroup} {γ : R.zeroGroup}
    (measures : OrbitalMeasureData μ γ) (f : R.zeroGroup → ℂ) : ℂ :=
  orbitalIntegral γ measures.quotient f

end Langlands.RealReductive
