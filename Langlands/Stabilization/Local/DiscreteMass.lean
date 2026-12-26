import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Langlands.TraceFormula.TwistedDiscrete.TraceStatement
import Langlands.TraceFormula.TwistedDiscrete.TransportStatement
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Multiplicity estimates and absolute convergence in MW X.7.3 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.DiscreteMass

variable {F : Type} [Field F] [NumberField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
  [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
  {D : AdelicTwist F M} {L : AdelicDiscreteModel D}

/-- One twist-fixed irreducible of the normalized automorphic action,
with a choice of unitary extension and finite multiplicity. -/
structure Fixed (L : AdelicDiscreteModel D) where
  P : PointedIrreducible L.B.action
  [fin : FiniteDimensional ℂ (multiplicity L.B.norm_action P)]
  A : P.space ≃ₗᵢ[ℂ] P.space
  cov : IsTwistedSelfIntertwiner L.B.action (adjoint L.B.θ L.B.a) L.B.ω P.space A

attribute [instance] Fixed.fin

namespace Fixed
variable (π : Fixed L)

def m : ℕ := Module.finrank ℂ (multiplicity L.B.norm_action π.P)

def z : ℂ :=
  operatorTrace (twistedMultiplicityOperator L.B.norm_action L.B.covariance π.P π.A π.cov)

def change (A : π.P.space ≃ₗᵢ[ℂ] π.P.space)
    (h : IsTwistedSelfIntertwiner L.B.action (adjoint L.B.θ L.B.a) L.B.ω π.P.space A) :
    Fixed L := { π with A := A, cov := h }

variable {f : AdelicGroupPoints F M → ℂ} (hf : Integrable f Measure.haar) (p : L.A)

def whole :=
  summandCompression (isotypicPart L.B.action L.B.norm_action π.P.space)
    (L.B.integrated hf p ∘L L.B.U.toContinuousLinearEquiv.toContinuousLinearMap)

def single :=
  summandCompression π.P.space (L.B.integrated hf p) ∘L
    π.A.toContinuousLinearEquiv.toContinuousLinearMap

def value : ℂ := operatorTrace (π.whole hf p)
def character : ℂ := operatorTrace (π.single hf p)

end Fixed

/-- The summability input (2) and the pointwise estimate (4), with `r`
the nonnegative sizes of the infinitesimal characters. -/
def Counting {I : Type} (π : I → Fixed L) (r : I → ℝ) (k : ℕ) : Prop :=
  Summable fun i => ((π i).m : ℝ) / (1 + r i) ^ k

def Rapid {I : Type} (π : I → Fixed L) (r : I → ℝ)
    {f : AdelicGroupPoints F M → ℂ} (hf : Integrable f Measure.haar) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i p,
    ‖(π i).character hf p‖ ≤ C / (1 + r i + ‖p‖) ^ N

/-- The isotypic formula and the summation step for the normalized
discrete action, at the height frequencies of X.5.1. -/
def Statement : Prop :=
  FixedIsotypicTraceStatement.{0,0} → MultiplicityTwistStatement.{0,0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F M} (L : AdelicDiscreteModel D),
    (∀ π : Fixed L,
      ‖π.z‖ ≤ (π.m : ℝ) ∧
      (∀ A h, ‖(π.change A h).z‖ = ‖π.z‖) ∧
      ∀ {f : AdelicGroupPoints F M → ℂ} (hf : Integrable f Measure.haar) (p : L.A),
        IsTraceClass (π.whole hf p) →
        IsTraceClass (π.single hf p) ∧ π.value hf p = π.z * π.character hf p) ∧
    ∀ {I : Type} (π : I → Fixed L) (r : I → ℝ), (∀ i, 0 ≤ r i) →
      ∀ k : ℕ, Counting π r k →
      (Summable fun i => ‖(π i).z‖ / (1 + r i) ^ k) ∧
      ∀ {f : AdelicGroupPoints F M → ℂ} (hf : Integrable f Measure.haar),
        (∀ i p, IsTraceClass ((π i).whole hf p)) →
        (∀ i, AEStronglyMeasurable ((π i).character hf) volume) →
        Rapid π r hf →
        (∀ i, Integrable ((π i).value hf)) ∧
        (∀ p, Summable fun i => ‖(π i).value hf p‖) ∧
        Summable fun i => ∫ p : L.A, ‖(π i).value hf p‖

end Langlands.Stabilization.Local.DiscreteMass
