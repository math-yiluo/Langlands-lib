import Langlands.Algebra.RankOneMatrixCasimirEvaluation
import Langlands.Shimura.Unitary.HarrisRankOneGeneration
import Langlands.Shimura.Unitary.SimilitudeLieChart

/-! # The Witt trace Casimir in the actual Harris Lie algebra -/

noncomputable section

open Algebra NumberField UniversalEnvelopingAlgebra
open Langlands.Algebra.RankOneMatrix
open Langlands.Algebra.LieEnvelopingEquiv (center enveloping enveloping_generator map_generator)
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "𝔤" => D.complexLieAlgebra
local notation "Z𝔤" => Subalgebra.center ℂ (U 𝔤)

/-- The distinguished Witt matrix Lie algebra in the complexified Lie algebra of
the actual real points. -/
def harrisActualWittLie : Mat →ₗ⁅ℂ⁆ 𝔤 :=
  (D.complexLieChartEquiv C).symm.toLieHom.comp (harrisWittLie C.distinguished r)

/-- Map the Witt matrix enveloping algebra using the inverse of the actual
complex Lie chart. -/
def harrisActualWittEnveloping : U Mat →ₐ[ℂ] U 𝔤 :=
  (enveloping (D.complexLieChartEquiv C).symm).toAlgHom.comp
    (harrisWittEnveloping C.distinguished r)

@[simp]
theorem harrisActualWittEnveloping_generator (X : Mat) :
    D.harrisActualWittEnveloping C (ι ℂ X) = ι ℂ (D.harrisActualWittLie C X) := by
  change enveloping (D.complexLieChartEquiv C).symm (harrisWittEnveloping C.distinguished r
    (ι ℂ X)) = _
  rw [map_generator, enveloping_generator]
  rfl

/-- The distinguished trace Casimir as an element of the actual enveloping centre. -/
def harrisActualWittCasimir : Z𝔤 :=
  center (enveloping (D.complexLieChartEquiv C).symm) (harrisWittCasimir C.distinguished r)

theorem harrisActualWittCasimir_val :
    (D.harrisActualWittCasimir C : U 𝔤) = D.harrisActualWittEnveloping C (traceSquare (r + 2)) :=
  rfl

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An evaluation with fixed Levi scalar and split eigenvalue `h + t * I` detects
scalar actions of the actual trace Casimir by the same quadratic polynomial as
in the Witt matrix algebra. -/
def HarrisActualWittCasimirEvaluationStatement (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ev : V →ₗ[ℂ] W) (h levi : ℂ) (t : ℝ) : Prop :=
  ev ≠ 0 →
  (∀ X : positive a b, ev.comp (π (D.harrisActualWittLie C X)) = 0) →
  ev.comp (π (D.harrisActualWittLie C (splitElement a b))) = (h + (t : ℂ) * Complex.I) • ev →
  ev.comp (lift ℂ π (D.harrisActualWittEnveloping C (leviTraceSquare a b))) = levi • ev →
  (imaginaryTraceSquarePolynomial (r + 2) h levi).natDegree = 2 ∧
    ∀ c : ℂ, lift ℂ π (D.harrisActualWittCasimir C : U 𝔤) = c • 1 →
      (imaginaryTraceSquarePolynomial (r + 2) h levi).eval (t : ℂ) = c

theorem harrisActualWittCasimirEvaluation (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ev : V →ₗ[ℂ] W) (h levi : ℂ) (t : ℝ) :
    D.HarrisActualWittCasimirEvaluationStatement C π ev h levi t := by
  intro hev hpositive hsplit hlevi
  let R := (lift ℂ π).comp (D.harrisActualWittEnveloping C)
  have hgenerator (X : Mat) : R (ι ℂ X) = π (D.harrisActualWittLie C X) := by
    simp only [R, AlgHom.comp_apply, harrisActualWittEnveloping_generator, lift_ι_apply]
  obtain ⟨hdegree, hscalar⟩ :=
    rankOneMatrixCasimirEvaluation R ev a b h levi (t : ℂ) (harrisWitt_indices_ne r) hev
      (fun X => by rw [hgenerator]; exact hpositive X)
      (by rw [hgenerator]; exact hsplit) hlevi
  refine ⟨hdegree, fun c hc => hscalar c ?_⟩
  rw [harrisActualWittCasimir_val] at hc
  exact hc

end Langlands.Shimura.CentralSimpleUnitaryData
