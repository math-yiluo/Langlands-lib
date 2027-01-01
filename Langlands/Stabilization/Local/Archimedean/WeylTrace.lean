import Langlands.Stabilization.Local.Archimedean.TraceMatrix
import Langlands.Stabilization.Local.Archimedean.AffineSeparation

/-! # Weyl averaging on a common list of spectral spaces (MW IX.8.6–7) -/
noncomputable section
open MeasureTheory
namespace Langlands.Stabilization.Local.Archimedean

/-- Analytic data on the common elliptic indices. -/
structure WeylTrace {F : Type} (S : AffineSpectrum.{0,0,0,0} F) where
  [norm : ∀ i, NormedAddCommGroup (S.X i)]
  [space : ∀ i, NormedSpace ℝ (S.X i)]
  [borel : ∀ i, BorelSpace (S.X i)]
  [positive : ∀ i, (S.μ i).IsOpenPosMeasure]
  weight : ∀ i, ∃ N : ℕ, Integrable (fun x : S.X i => ((1 + ‖x‖) ^ N)⁻¹) (S.μ i)
  move : ∀ g i, ∃ (e : S.X i ≃ₗᵢ[ℝ] S.X (g • i)) (b : S.X (g • i)),
    ∀ x, S.move g i x = e x + b
  approx : S.Approximation

namespace WeylTrace
variable {F T : Type} {S : AffineSpectrum.{0,0,0,0} F} (A : WeylTrace S)

def columns : TraceSpaces F where
  I := S.H
  X := S.X
  norm := A.norm
  space := A.space
  μ := S.μ
  χ := S.χ

def Expansion (P : TraceControl T) (J : T → F → ℂ) (v : T → S.Coeff) : Prop :=
  let _ := A.norm
  let _ := A.space
  (∀ i, P.Rapid (fun a => v a i)) ∧ ∀ a, S.Represents (v a) (J a)

def Solution (P : TraceControl T) (J : T → F → ℂ) (v : T → S.Coeff) : Prop :=
  A.Expansion P J v ∧ ∀ a, S.Symmetric (v a)

end WeylTrace

/-- Symmetrizing a rapid expansion, separation on the common family,
and the subtraction used for the defect. -/
def WeylTraceStatement : Prop :=
  TraceEstimatesStatement.{0,0,0,0} → AffineSpectrumStatement.{0,0,0,0,0,0,0} →
  AffineSeparationStatement.{0,0,0,0} →
  ∀ {F T : Type} {S : AffineSpectrum.{0,0,0,0} F} (A : WeylTrace S) (P : TraceControl T),
    (∀ J u, A.Expansion P J u → A.Solution P J (fun a => S.average (u a))) ∧
    (∀ J u v, A.Solution P J u → A.Solution P J v → u = v) ∧
    ∀ J L u v, A.Solution P J u → A.Solution P L v → A.Solution P (J - L) (u - v)

end Langlands.Stabilization.Local.Archimedean
