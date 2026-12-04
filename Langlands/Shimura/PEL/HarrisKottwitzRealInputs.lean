import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-! # Harmonic-analytic inputs of Kottwitz's Lemmas 3.1 and 3.2 for the Harris group

Four propositions about the real points of the Harris similitude group: the
discrete-series packet attached to an irreducible finite-dimensional coefficient,
the existence of centrally covariant signed pseudo-coefficients, the stable orbital
integrals of every such function (Kottwitz 1992, Lemma 3.1), and the Euler–Poincaré
trace of a full family of them (Kottwitz 1992, Lemma 3.2). The file states them and
does not prove them. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
set_option quotPrecheck false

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

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- Covariance of a test function under the whole real centre by `χ`. A
`TestFunction` is only required to be covariant under the positive real scalars. -/
def IsCentrallyCovariant {χ : Subgroup.center G →* ℂˣ} (f : TestFunction σ χ) : Prop :=
  ∀ (z : Subgroup.center G) (g : G), f.toFun ((z : G) * g) = (χ z : ℂ) * f.toFun g

/-- Harish-Chandra's discrete series at the dual infinitesimal character: for an
irreducible coefficient with central character `χ`, the essentially
discrete-series representations with central character `χ⁻¹` and the
infinitesimal character of the contragredient form a nonempty finite set of
equivalence classes, listed without repetition by a finite family. -/
def HarrisDiscreteSeriesPacketStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
    ∃ (m : ℕ) (packet : Fin m → RealRepresentation.{u,v,w,h} D C),
      0 < m ∧
      (Pairwise fun i j => ¬ (packet i).IsEquivalent (packet j)) ∧
      (∀ i, IsPacketMember D C ρ μ χ (packet i)) ∧
      ∀ P : RealRepresentation.{u,v,w,h} D C,
        IsPacketMember D C ρ μ χ P → ∃ i, P.IsEquivalent (packet i)

/-- Clozel–Delorme pseudo-coefficients with Kottwitz's sign: every member of the
packet has a test function, covariant under the whole real centre by `χ`, whose
trace is `(-1)^(n-1)` on that member and `0` on every other tempered representation
with central character `χ⁻¹`, which vanishes off the dual infinitesimal character
and has integer traces on it. -/
def HarrisPseudoCoefficientExistenceStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P₀ : RealRepresentation.{u,v,w,h} D C, IsPacketMember D C ρ μ χ P₀ →
    ∃ f : TestFunction σ χ,
      IsCentrallyCovariant D f ∧ HasSignedPseudoCoefficientTraces D C ρ μ P₀ f

/-- Kottwitz's Lemma 3.1: every centrally covariant signed pseudo-coefficient of a
packet member has the stable orbital values on every semisimple stable class. -/
def HarrisPseudoCoefficientStableOrbitalStatement [FiniteDimensional L W] : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ (P₀ : RealRepresentation.{u,v,w,h} D C) (f : TestFunction σ χ),
    IsPacketMember D C ρ μ χ P₀ → IsCentrallyCovariant D f →
    HasSignedPseudoCoefficientTraces D C ρ μ P₀ f →
    HasStableOrbitalValues D C ρ μ f.toFun

/-- Kottwitz's Lemma 3.2 in summed form: for a complete list of the packet without
repetition and a centrally covariant signed pseudo-coefficient of each member, the
traces of these functions on any irreducible representation with central character
`χ⁻¹` add up to its Euler–Poincaré characteristic divided by the number of connected
components of the real adjoint quotient. -/
def HarrisEulerPoincareTraceStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ (m : ℕ) (packet : Fin m → RealRepresentation.{u,v,w,h} D C)
    (f : Fin m → TestFunction σ χ),
    (Pairwise fun i j => ¬ (packet i).IsEquivalent (packet j)) →
    (∀ i, IsPacketMember D C ρ μ χ (packet i)) →
    (∀ P : RealRepresentation.{u,v,w,h} D C,
      IsPacketMember D C ρ μ χ P → ∃ i, P.IsEquivalent (packet i)) →
    (∀ i, IsCentrallyCovariant D (f i)) →
    (∀ i, HasSignedPseudoCoefficientTraces D C ρ μ (packet i) (f i)) →
    ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
      ∃ z : Fin m → ℂ, (∀ i, P.HasTrace μ (f i).toFun (z i)) ∧
        ∑ i, z i = eulerPoincare D C ρ P / (componentCount σ : ℂ)

/-- The four harmonic-analytic inputs together. -/
def HarrisKottwitzRealInputsStatement [FiniteDimensional L W] : Prop :=
  HarrisDiscreteSeriesPacketStatement.{u,v,w,a,h} D C ρ ∧
  HarrisPseudoCoefficientExistenceStatement.{u,v,w,a,h} D C ρ ∧
  HarrisPseudoCoefficientStableOrbitalStatement.{u,v,w,a,h} D C ρ ∧
  HarrisEulerPoincareTraceStatement.{u,v,w,a,h} D C ρ

end Langlands.Shimura.KottwitzReal
