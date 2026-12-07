import Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingReduction
import Langlands.Shimura.PEL.HarrisFinitePartInfinitesimalCharacterProof
import Langlands.Shimura.PEL.HarrisCohomologyInfinitesimalCharacterProof
import Langlands.Shimura.PEL.HarrisTemperedCohomologicalDiscreteSeriesProof

/-! # Vanishing of tempered relative Lie algebra cohomology outside the packet

This file proves `HarrisTemperedCohomologyVanishingStatement` of
`Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`: for a tempered representation
of the Harris similitude group with central character `χ⁻¹` that is not a member of
the discrete-series packet of an irreducible coefficient with central character `χ`,
the relative Lie algebra cohomology vanishes in every degree (Borel–Wallach I.5.3,
III.5.1–5.2). The proof applies `harrisTemperedCohomologyVanishingReduction` to the
three theorems `harrisFinitePartInfinitesimalCharacter`,
`harrisCohomologyInfinitesimalCharacter` and `harrisTemperedCohomologicalDiscreteSeries`. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The relative Lie algebra cohomology of a tempered representation with central
character `χ⁻¹` outside the discrete-series packet of an irreducible coefficient with
central character `χ` vanishes in every degree. -/
theorem harrisTemperedCohomologyVanishing [FiniteDimensional L W] :
    HarrisTemperedCohomologyVanishingStatement.{u,v,w,a,h} D C ρ :=
  harrisTemperedCohomologyVanishingReduction D C ρ
    (harrisFinitePartInfinitesimalCharacter (D := D) (C := C))
    (harrisCohomologyInfinitesimalCharacter (D := D) (C := C) (ρ := ρ))
    (harrisTemperedCohomologicalDiscreteSeries (D := D) (C := C) (ρ := ρ))

end Langlands.Shimura.KottwitzReal
