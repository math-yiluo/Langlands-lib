import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction
import Langlands.Shimura.Unitary.KottwitzSplitChartOrbitalTransport
import Langlands.Shimura.Unitary.SplitSymmetricCondition

/-! # Regularity of rational points in the real and finite charts -/

noncomputable section

open NumberField Polynomial
open scoped TensorProduct
open Langlands.CentralSimple Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution

/-- Separability of the rational reduced characteristic polynomial gives regularity
in every Harris real and geometric finite matrix chart. -/
abbrev RationalRegularityInChartsStatement : Prop :=
  ∀ (γ : (σ).similitudes), IsRegularRational D γ →
    (∀ {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ),
      KottwitzReal.IsRegularSemisimple D C ((σ).diagonalPoints ℝ γ)) ∧
    (∀ (p : ℕ) [Fact p.Prime]
      {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
      {θ : ℂ →+* PadicAlgCl p} (C : GeometricChart c θ),
      KottwitzLocal.IsRegularSemisimple C ((σ).diagonalPoints (BaseField p) γ))

theorem rationalRegularityInCharts : RationalRegularityInChartsStatement D := by
  intro γ hγ
  let := D.finite
  let := D.central
  let := D.simple
  let a : A := (σ).underlyingUnit γ
  change (reducedCharpoly K A a).Separable at hγ
  constructor
  · intro Φ C τ
    let : Algebra E ℝ := τ.toAlgebra
    let : Algebra K ℂ := (Φ τ).toAlgebra
    have hpoly : (reducedCharpoly K A a).map (Φ τ) =
        (KottwitzReal.pointMatrices D C ((σ).diagonalPoints ℝ γ) τ).charpoly := by
      rw [KottwitzReal.pointMatrices, show ((σ).diagonalPoints ℝ γ).realElement =
        (1 : ℝ) ⊗ₜ[ℚ] a from rfl, CentralSimpleUnitaryData.realMatrixEquiv,
        HarrisSignatureCharts.realMatrixEquiv_tmul]
      exact FiniteUnitary.reducedCharpoly_eq_of_centerCompatibleChart D.dimension
        (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ) a
    rw [← hpoly]
    exact Polynomial.nodup_roots (hγ.map (f := Φ τ))
  · intro p _ c θ C i
    let w := harrisPlace p θ i
    let L := w.1.adicCompletion K
    have hdim : reducedDegree K A = n := by
      change Nat.sqrt (Module.finrank K A) = n
      rw [D.dimension, pow_two, Nat.sqrt_eq]
    let e := (c.charts w).trans (Matrix.reindexAlgEquiv L L (finCongr hdim.symm))
    have hpoly : (reducedCharpoly K A a).map (algebraMap K L) =
        (c.charts w (1 ⊗ₜ[K] a)).charpoly := by
      rw [reducedCharpoly_map_chart K A e]
      exact Matrix.charpoly_reindex _ _
    have heval :
        chartEquiv c.charts ((1 : BaseField p) ⊗ₜ[ℚ] a) w =
          c.charts w (1 ⊗ₜ[K] a) :=
      congrArg (c.charts w) ((PlaceTensor.placeTensorEquiv_tmul (rationalPrimePlace p) A
        (1 : BaseField p) a w).trans (by rw [map_one]))
    rw [pointMatrices_baseGeometricPoints, Matrix.charpoly_map]
    change (Polynomial.map (C.placeEmbedding i)
      ((chartEquiv c.charts ((1 : BaseField p) ⊗ₜ[ℚ] a) w).charpoly)).Separable
    rw [heval, ← hpoly]
    exact (hγ.map (f := algebraMap K L)).map

end Langlands.Shimura.KottwitzGlobal
