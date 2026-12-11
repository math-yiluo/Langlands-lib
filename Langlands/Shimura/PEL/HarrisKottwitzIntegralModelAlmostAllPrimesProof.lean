import Langlands.Shimura.PEL.HarrisKottwitzIntegralUniformModuli
import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentabilityExistenceProof
import Langlands.Shimura.PEL.HarrisKottwitzIntegralGenericProper
import Langlands.Shimura.PEL.HarrisTaylorCMDivisionValuativeExistenceProof

/-! # Integral Harris moduli schemes at almost all primes -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {τ₀ : L →+* ℂ} [Algebra L K]
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (P : Prerequisites.{0}) (h : Global.RationalProfiniteIntegerAdeleComparison)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- **Integral Harris moduli schemes at almost all primes.** The model over `S`-integers of
`integralGlobalModel`, the existence and finiteness of the integral representing schemes
(`integralRepresentabilityExistence`) and, in the division case, proper generic fibres
(`integralGenericProper_of_discreteValuativeExistence` with
`divisionCMDiscreteValuativeExistence`) give `IntegralModelAlmostAllPrimesStatement`. -/
theorem integralModelAlmostAllPrimes :
    IntegralModelAlmostAllPrimesStatement D C P h compatibility := by
  have : IsCMField K := IsCMField.ofCMExtension E K
  have hExist : ∀ (p : ℕ) [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
      (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p),
      IntegralRepresentabilityExistenceStatement Dat P hAway compatibility := by
    intro p _ Dat hAway
    exact integralRepresentabilityExistence Dat P hAway compatibility
  exact integralModelAlmostAllPrimes_of_globalModel D C P h compatibility hExist
    (integralGlobalModel D C P h compatibility)
    (integralGenericProper_of_discreteValuativeExistence D C h P compatibility hExist
      (HarrisTaylorCMWeilLevel.divisionCMDiscreteValuativeExistence D C _ _ _ _ _ _ _ _ _ _ _ _
        _ _))

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
