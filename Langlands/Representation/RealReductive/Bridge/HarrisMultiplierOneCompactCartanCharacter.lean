import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentCompactCartanReduction
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentTransfer
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentTorusFormula
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentInfinitesimalCharacter
import Langlands.Representation.RealReductive.DiscreteSeriesCompactCartanCharacterProof

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical TensorProduct

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- Harish-Chandra's compact Cartan character formula for irreducible summands on the
multiplier-one Harris group, with the parameter fixed up to blockwise permutation. -/
theorem harrisMultiplierOneCompactCartanCharacter :
    HarrisMultiplierOneCompactCartanCharacterStatement.{u, v, w, h} D C :=
  letI : Module.Finite ℚ A := D.finite_rat
  harrisIdentityComponentCompactCartanReduction D C
    (discreteSeriesCompactCartanCharacter.{w, w, h} (harrisSimilitude D C).identityComponent)
    ⟨harrisIdentityComponentTransfer D C, harrisIdentityComponentTorusFormula D C,
      harrisIdentityComponentInfinitesimalCharacter D C⟩

end Langlands.RealReductive.Bridge
