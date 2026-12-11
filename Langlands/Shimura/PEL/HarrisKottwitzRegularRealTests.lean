import Langlands.Shimura.PEL.HarrisKottwitzRealInputsReduction
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open Langlands.TraceFormula

universe u v w a h

section RealTests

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
  [FiniteDimensional L W]

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- **The real test functions of Kottwitz at the regular semisimple points.** The conclusion of
`HarrisKottwitzRealTestsStatement` with the stable orbital formula asked at the regular
semisimple points: for an irreducible coefficient `ρ` with central character `χ` and every Haar
measure `μ` on the norm-one group, stable-class measures exist at every regular semisimple
point, and the packet at the dual infinitesimal character, of size `m > 0`, has signed
pseudo-coefficients `f i` with `HasRegularStableOrbitalValues`, whose average has
`HasRegularStableOrbitalValues` and the trace `ep(P) / (m · componentCount σ)` on every
irreducible admissible `P` with central character `χ⁻¹`. -/
def HarrisKottwitzRegularRealTestsStatement : Prop :=
  have := ‹FiniteDimensional L W›;
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ →
  Finite (ConnectedComponents (adjointQuotient σ)) ∧ 0 < componentCount σ ∧
  ∃ χ : Subgroup.center G →* ℂˣ,
    HasCentralCharacter σ (D.coefficientRepresentation ρ) χ ∧
    ∀ μ : Measure G₁, IsHaarMeasure μ →
      (∀ γ : G, IsRegularSemisimple D C γ → Nonempty (StableClassMeasures D C μ γ)) ∧
      ∃ (m : ℕ) (packet : Fin m → RealRepresentation.{u,v,w,h} D C)
        (f : Fin m → TestFunction σ χ),
        0 < m ∧
        (Pairwise fun i j => ¬ (packet i).IsEquivalent (packet j)) ∧
        (∀ i, IsPacketMember D C ρ μ χ (packet i)) ∧
        (∀ P : RealRepresentation.{u,v,w,h} D C,
          IsPacketMember D C ρ μ χ P → ∃ i, P.IsEquivalent (packet i)) ∧
        (∀ i, HasSignedPseudoCoefficientTraces D C ρ μ (packet i) (f i) ∧
          HasRegularStableOrbitalValues D C ρ μ (f i).toFun) ∧
        HasRegularStableOrbitalValues D C ρ μ (packetAverage D f) ∧
        ∀ P : RealRepresentation.{u,v,w,h} D C,
          HasCentralCharacter σ P.linearAction χ⁻¹ →
          (∀ i : ℕ, FiniteDimensional ℂ (relativeCohomology D C ρ P i)) ∧
          P.HasTrace μ (packetAverage D f)
            (eulerPoincare D C ρ P / ((m * componentCount σ : ℕ) : ℂ))

/-- **The regular real tests from the regular inputs.** The existence of centrally covariant
signed pseudo-coefficients, the regular case of Kottwitz's Lemma 3.1 and the summed form of his
Lemma 3.2 imply `HarrisKottwitzRegularRealTestsStatement`; the discrete-series packet is
`harrisDiscreteSeriesPacket`. The proof follows `harrisKottwitzRealInputsReduction`, with the
average of regular stable orbital values and the Haar scaling read at the regular semisimple
points. It uses neither `HarrisStableOrbitalEllipticLimitStatement` nor
`HarrisStableOrbitalNonEllipticVanishingStatement`. -/
def HarrisKottwitzRegularRealInputsReductionStatement : Prop :=
  HarrisPseudoCoefficientExistenceStatement.{u,v,w,a,h} D C ρ →
  HarrisRegularPseudoCoefficientStableOrbitalStatement.{u,v,w,a,h} D C ρ →
  HarrisEulerPoincareTraceStatement.{u,v,w,a,h} D C ρ →
  HarrisKottwitzRegularRealTestsStatement.{u,v,w,a,h} D C ρ

end RealTests

section CentreProjection

variable {E F A : Type}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  [FiniteDimensional L W]

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- **Central projection at the regular semisimple points.** The regular form of
`exists_centrallyCovariant_with_stableOrbitalValues_and_traces`: a test function with central
character `χ` (the central character of the coefficient), Kottwitz's stable orbital formula at
every regular semisimple point and the trace `ep(P) / N` on every irreducible admissible `P`
with central character `χ⁻¹` has a centrally covariant replacement with the same two
properties. The proof is that of the published theorem: the average over the compact centre
of the norm-one group preserves regular semisimplicity, the trace of the coefficient changes
by the central character and the compact-form sign and measure do not change. -/
def RegularCentreProjectionStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ (f : TestFunction σ χ) (N : ℕ),
    HasRegularStableOrbitalValues D C ρ μ f.toFun →
    (∀ P : RealRepresentation.{0, 0, 0, 0} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ →
      P.HasTrace μ f.toFun (eulerPoincare D C ρ P / (N : ℂ))) →
    ∃ f' : TestFunction σ χ, IsCentrallyCovariant D f' ∧
      HasRegularStableOrbitalValues D C ρ μ f'.toFun ∧
      ∀ P : RealRepresentation.{0, 0, 0, 0} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ →
        P.HasTrace μ f'.toFun (eulerPoincare D C ρ P / (N : ℂ))

end CentreProjection

end Langlands.Shimura.KottwitzReal
