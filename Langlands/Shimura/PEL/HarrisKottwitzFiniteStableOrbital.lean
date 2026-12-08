import Langlands.Shimura.PEL.HarrisKottwitzTamagawa
import Langlands.Shimura.Unitary.KottwitzOrdinaryCentralizerTangentSpace
import Langlands.Algebra.RegularTrace

/-! # Signed stable orbital integrals on Harris finite adelic points -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter NumberField
open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical ENNReal NNReal TensorProduct Langlands.Shimura.KottwitzLocal

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzLocal KottwitzUnramified

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "σD" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σD

private abbrev pointCentralizer {G : Type} [Group G] (x : G) :=
  twistedCentralizer (MonoidHom.id G) x

/-- Stable conjugacy on finite adelic points is geometric conjugacy at every finite prime. -/
def IsFiniteStablyConjugate (x y : Gf) : Prop :=
  ∀ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩
    KottwitzLocal.IsStablyConjugate (σ := D.toSecondKindInvolution)
      (AlgebraInvolution.finiteLocalMap σD (rationalPrimePlace p.val) x)
      (AlgebraInvolution.finiteLocalMap σD (rationalPrimePlace p.val) y)

section Local

variable (p : ℕ) [Fact p.Prime]

local notation "Qp" => BaseField p
local notation "Ap" => (Qp ⊗[ℚ] A)
local notation "Gv" => AlgebraInvolution.Points σD Qp

private def skewPart (b : Ap × Qp) : Ap :=
  b.1 - algebraMap Qp Ap (b.2 / 2)

/-- The rational trace pairing on the skew-adjoint part of the tangent space,
together with the product pairing on the infinitesimal multiplier. -/
private def finiteTracePairing (b c : Ap × Qp) : Qp :=
  Langlands.Algebra.regularTrace Qp Ap (skewPart p b * skewPart p c) / (2 * n) + b.2 * c.2

/-- The raw Haar density in the Cayley coordinates on an ordinary local centralizer. -/
def HasFiniteTraceDensity (x : Gv) (μ : Measure (pointCentralizer x)) : Prop :=
  ∃ V : CentralizerTangentVolume (σ := D.toSecondKindInvolution) x,
    V.scale = Real.toNNReal (Real.sqrt ‖baseFieldEquiv p
      (Matrix.of fun i j => finiteTracePairing (n := n) p (V.basis i) (V.basis j)).det‖) ∧
    V.AssociatedOrdinaryHaar x μ

/-- A model of the local centralizer and a quasi-split inner form determining its sign. -/
structure FiniteCentralizerSign (x : Gv) where
  model : CentralizerModel (σ := D.toSecondKindInvolution) (AlgHom.id Qp Qp) x
  quasiSplit : QuasiSplitCentralizer p
  inner : quasiSplit.action.IsEtaleInnerForm model.group

/-- The Kottwitz sign of the centralizer over the finite completion. -/
def FiniteCentralizerSign.value {x : Gv} (S : FiniteCentralizerSign D p x) : ℂ :=
  KottwitzLocal.centralizerSign S.quasiSplit S.model.group S.inner

end Local

/-- The restriction of finite adelic evaluation to the centralizer of the chosen point. -/
def finiteCentralizerComponent (x : Gf) (v : Global.FinitePlace ℚ)
    (g : pointCentralizer x) : pointCentralizer (AlgebraInvolution.finiteLocalMap σD v x) :=
  ⟨AlgebraInvolution.finiteLocalMap σD v g.val, by
    change (AlgebraInvolution.finiteLocalMap σD v g.val)⁻¹ *
      AlgebraInvolution.finiteLocalMap σD v x *
      AlgebraInvolution.finiteLocalMap σD v g.val = AlgebraInvolution.finiteLocalMap σD v x
    rw [← map_inv, ← map_mul, ← map_mul]
    exact congrArg (AlgebraInvolution.finiteLocalMap σD v) g.property⟩

variable (L₀ L : Type) [Field L₀] [NumberField L₀] [Field L] [NumberField L]

/-- The finite measure on an actual centralizer, with trace-density factors at
all rational finite places and convergence factors from its character fields. -/
structure FiniteCentralizerMeasure (x : Gf) where
  measure : Measure (pointCentralizer x)
  [haar : measure.IsHaarMeasure]
  [rightInvariant : measure.IsMulRightInvariant]
  base : ∀ v : Global.FinitePlace ℚ, Set (pointCentralizer (AlgebraInvolution.finiteLocalMap σD v x))
  localMeasure : ∀ v : Global.FinitePlace ℚ,
    Measure (pointCentralizer (AlgebraInvolution.finiteLocalMap σD v x))
  density : ∀ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩
    HasFiniteTraceDensity D p.val (AlgebraInvolution.finiteLocalMap σD (rationalPrimePlace p.val) x)
      (localMeasure (rationalPrimePlace p.val))
  product : IsTamagawaFiniteProduct (finiteCentralizerComponent D x) base localMeasure
    (similitudeConvergenceFactor L₀ L) (similitudeConvergenceResidue L₀ L) measure

attribute [instance] FiniteCentralizerMeasure.haar FiniteCentralizerMeasure.rightInvariant

/-- The finite orbital measure and the signs on the local centralizers of its point. -/
structure FiniteOrbitalMeasures (μf : Measure Gf) (x : Gf) where
  centralizer : FiniteCentralizerMeasure D L₀ L x
  quotient : Measure (LeftQuotient (pointCentralizer x))
  compatible : IsCompatible (pointCentralizer x) μf centralizer.measure quotient
  localSign : ∀ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩
    FiniteCentralizerSign D p.val (AlgebraInvolution.finiteLocalMap σD (rationalPrimePlace p.val) x)
  eventuallyOne : ∀ᶠ p : Nat.Primes in cofinite, letI : Fact p.val.Prime := ⟨p.property⟩
    (localSign p).value = 1

/-- The product of the local centralizer signs of a finite adelic point. -/
def FiniteOrbitalMeasures.sign {μf : Measure Gf} {x : Gf}
    (M : FiniteOrbitalMeasures D L₀ L μf x) : ℂ :=
  ∏ᶠ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩
    (M.localSign p).value

/-- Ordinary finite adelic conjugacy classes in a stable class with measures and
local signs, covering the ordinary classes that meet the nonzero locus of the test. -/
structure FiniteStableClassMeasures (μf : Measure Gf) (γ : Gf) (φ : Gf → ℂ) where
  size : ℕ
  representatives : Fin size → Gf
  inStableClass : ∀ i, IsFiniteStablyConjugate D γ (representatives i)
  distinct : Pairwise fun i j => ¬ IsConj (representatives i) (representatives j)
  covers : ∀ x : Gf, IsFiniteStablyConjugate D γ x →
    (∃ h : Gf, φ (h⁻¹ * x * h) ≠ 0) → ∃ i, IsConj (representatives i) x
  orbital : ∀ i, FiniteOrbitalMeasures D L₀ L μf (representatives i)

/-- The signed finite adelic orbital integrals in one stable class. -/
def finiteStableOrbitalIntegral {μf : Measure Gf} {γ : Gf} {φ : Gf → ℂ}
    (M : FiniteStableClassMeasures D L₀ L μf γ φ) : ℂ :=
  ∑ i, (M.orbital i).sign * orbitalIntegral (M.representatives i) (M.orbital i).quotient φ

end Langlands.Shimura.KottwitzGlobal
