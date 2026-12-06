import Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs
import Langlands.Shimura.PEL.HarrisPositiveCovariance
import Langlands.Shimura.PEL.HarrisSplitCovariance

/-! # The Casimir on the imaginary line of a Harris compact picture -/

noncomputable section

open Algebra NumberField MeasureTheory UniversalEnvelopingAlgebra
open Langlands.Algebra.RankOneMatrix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)
  {V M W : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup W] [NormedSpace ℂ W]

local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "𝔤" => D.complexLieAlgebra
local notation "X" => harrisRealSplitGenerator D C
local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)

/-- Orbit derivatives and evaluation identities at an imaginary relative parameter.
The evaluation is nonzero on the image of the vectors with the given Lie action. -/
def HarrisCompactPictureCasimirInput (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (act : G → M → M) (j : V →ₗ[ℂ] M) (ev : M →L[ℂ] W) (h levi : ℂ) (t : ℝ) : Prop :=
  let s := (t : ℂ) * Complex.I
  let e := ev.toLinearMap.comp j
  e ≠ 0 ∧
  (∀ v, HasDerivAt (fun x : ℝ => act (D.pointsExp C (x • X)) (j v))
    (j (π ((1 : ℂ) ⊗ₜ[ℝ] X) v)) 0) ∧
  (∀ (v : V) (x : ℝ), ev (act (D.pointsExp C (x • X)) (j v)) =
    (Complex.exp (h * (x : ℂ)) *
      (harrisRealRankOneTwist D C (Nat.succ_pos r) s (harrisRealSplitPoint D C x) : ℂ)) •
        ev (j v)) ∧
  (∀ (Y : D.realLieAlgebra), HarrisRealPositiveDirection D C Y → ∀ v,
    HasDerivAt (fun x : ℝ => act (D.pointsExp C (x • Y)) (j v))
      (j (π ((1 : ℂ) ⊗ₜ[ℝ] Y) v)) 0) ∧
  (∀ (Y : D.realLieAlgebra) (hY : HarrisRealPositiveDirection D C Y) (v : V) (x : ℝ),
    ev (act (D.pointsExp C (x • Y)) (j v)) =
      (harrisRealRankOneTwist D C (Nat.succ_pos r) s (harrisRealPositivePoint D C hY x) : ℂ) •
        ev (j v)) ∧
  e.comp (lift ℂ π (D.harrisActualWittEnveloping C (leviTraceSquare a b))) = levi • e

/-- Continuous evaluation in a normed model detects each scalar action of the
distinguished Casimir by the quadratic polynomial on the imaginary line. -/
def HarrisCompactPictureCasimirStatement (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (act : G → M → M) (j : V →ₗ[ℂ] M) (ev : M →L[ℂ] W) (h levi : ℂ) (t : ℝ) : Prop :=
  HarrisCompactPictureCasimirInput D C π act j ev h levi t →
  ∀ c : ℂ, lift ℂ π (D.harrisActualWittCasimir C) = c • 1 →
    (imaginaryTraceSquarePolynomial (r + 2) h levi).eval (t : ℂ) = c

theorem harrisCompactPictureCasimir (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (act : G → M → M) (j : V →ₗ[ℂ] M) (ev : M →L[ℂ] W) (h levi : ℂ) (t : ℝ) :
    HarrisCompactPictureCasimirStatement D C π act j ev h levi t := by
  rintro ⟨hne, hsplitDeriv, hsplitCov, hposDeriv, hposCov, hlevi⟩
  let s := (t : ℂ) * Complex.I
  have hsplit := harrisSplitCovariance D C π act j ev h s hsplitDeriv hsplitCov
  have hpos := harrisPositiveCovariance D C π act j ev s hposDeriv hposCov
  exact (D.harrisActualWittCasimirEvaluation C π (ev.toLinearMap.comp j) h levi t
    hne hpos hsplit hlevi).2

/-- For a one-dimensional basic family, a common split exponent and Levi scalar
give the polynomial and injective coordinate for the scalar test on its actual
constituents. -/
def HarrisBasicFamilyCasimirStatement {χ : Subgroup.center G →* ℂˣ}
    {μ : Measure ↥(normOne D.rationalInvolution)} (B : BasicTraceFamily.{u,v,w,h} D C χ μ)
    (M W : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (h levi : ℂ) : Prop :=
  B.dim = 1 →
  (∀ t (k : Fin (B.length t)), ∃ (act : G → M → M)
    (j : (B.constituent t k).finitePart.toSubmodule →ₗ[ℂ] M) (ev : M →L[ℂ] W),
    HarrisCompactPictureCasimirInput D C (B.constituent t k).lie act j ev h levi
      (t ⟨0, B.dim_pos⟩)) →
  ∃ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤))
    (i : Fin B.dim) (p : Polynomial ℂ),
    Function.Injective (fun t : Fin B.dim → ℝ => (t i : ℂ)) ∧ 0 < p.natDegree ∧
    ∀ t (k : Fin (B.length t)) (c : ℂ),
      lift ℂ (B.constituent t k).lie z = c • 1 → p.eval (t i : ℂ) = c

theorem harrisBasicFamilyCasimir {χ : Subgroup.center G →* ℂˣ}
    {μ : Measure ↥(normOne D.rationalInvolution)} (B : BasicTraceFamily.{u,v,w,h} D C χ μ)
    (M W : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (h levi : ℂ) :
    HarrisBasicFamilyCasimirStatement D C B M W h levi := by
  intro hdim hmodel
  let i : Fin B.dim := ⟨0, B.dim_pos⟩
  let p := imaginaryTraceSquarePolynomial (r + 2) h levi
  refine ⟨D.harrisActualWittCasimir C, i, p, ?_, ?_, ?_⟩
  · intro x y heq
    funext j
    have hj : j = i := Fin.ext (by
      have hlt := j.isLt
      change j.val = 0
      omega)
    rw [hj]
    exact Complex.ofReal_injective heq
  · change 0 < (imaginaryTraceSquarePolynomial (r + 2) h levi).natDegree
    rw [imaginaryTraceSquarePolynomial_natDegree]
    decide
  · intro t k
    obtain ⟨act, j, ev, hinput⟩ := hmodel t k
    exact harrisCompactPictureCasimir D C (B.constituent t k).lie act j ev h levi (t i) hinput

end Langlands.Shimura.KottwitzReal
