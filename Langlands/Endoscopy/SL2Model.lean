import Langlands.Endoscopy.TateRecovery
import Langlands.Endoscopy.InductionTransport
import Langlands.GroupScheme.SpecialLinearBinaryUpper
import Langlands.GroupScheme.SplitExistence.ChevalleyData
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.Representation.Shahidi.Induction
import Mathlib.Topology.Algebra.Group.Matrix

/-! # The pinned SL₂ chart for the Jacquet and intertwining integrals -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis
open Langlands.GroupScheme.SpecialLinear.BinaryUpper Langlands.GroupScheme.SplitExistence
open scoped NNReal

namespace Langlands.Endoscopy.SL2

universe u

abbrev G (F : Type u) [Field F] := Matrix.SpecialLinearGroup (Fin 2) F
abbrev B (F : Type u) [Field F] := subgroup F

variable {F : Type u} [Field F]

/-- The element of the open cell at `b`, with the inverse pinned lift. -/
def chart (b : F) : G F := sl2Weyl⁻¹ * sl2Upper b

/-- The first diagonal entry. The original diagonal character reads the last. -/
def first (F : Type u) [Field F] : B F →* Fˣ := diagonalHom⁻¹

@[simp] theorem first_val (g : B F) : (first F g : F) = g.val 0 0 := rfl

/-- The Borel coordinates of the induction law. -/
def upper (a : Fˣ) (b : F) : B F :=
  ⟨sl2Diag a * sl2Upper b, by
    change ((sl2Diag a * sl2Upper b : G F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    simp [sl2Diag, sl2Upper, Fin.sum_univ_two]⟩

@[simp] theorem first_upper (a : Fˣ) (b : F) : first F (upper a b) = a := by
  apply Units.ext
  rw [first_val]
  change ((sl2Diag a * sl2Upper b : G F) : Matrix (Fin 2) (Fin 2) F) 0 0 = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  simp [sl2Diag, sl2Upper, Fin.sum_univ_two]

/-- The simple root on the diagonal torus is the square of the first entry. -/
theorem root_action (a : Fˣ) (b : F) :
    sl2Diag a * sl2Upper b = sl2Upper ((a : F) ^ 2 * b) * sl2Diag a := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [sl2Diag, sl2Upper, Fin.sum_univ_two]
  field_simp

/-- Conjugation by the pinned lift inverts the torus. -/
theorem weyl_action (a : Fˣ) : sl2Weyl * sl2Diag a = sl2Diag a⁻¹ * sl2Weyl := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [sl2Diag, sl2Weyl, Fin.sum_univ_two]

theorem chart_matrix (b : F) :
    (chart b : Matrix (Fin 2) (Fin 2) F) = !![0, -1; 1, b] := by
  rw [chart, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.SL2_inv_expl]
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [sl2Weyl, sl2Upper, Fin.sum_univ_two]

/-- The factor on the left of the new chart is `[[x⁻¹, -1], [0, x]]`. -/
theorem chart_mul_chart (x : Fˣ) (b : F) :
    chart (x : F) * chart b = (upper x⁻¹ (-(x : F))).val * chart (-(↑x⁻¹ : F) + b) := by
  apply Subtype.ext
  change ((chart (x : F) * chart b : G F) : Matrix (Fin 2) (Fin 2) F) = _
  simp only [upper, Matrix.SpecialLinearGroup.coe_mul, chart_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, sl2Upper, Matrix.mul_apply, Fin.sum_univ_two, mul_add]

variable [TopologicalSpace F]

theorem continuous_first : Continuous (first F) := by
  rw [Units.continuous_iff]
  change Continuous (fun b : B F => b.val 0 0) ∧ Continuous (fun b : B F => b.val 1 1)
  constructor <;> fun_prop

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- The positive half modulus on the upper Borel. -/
def halfModulus (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] : Induction.SmoothCharacter ℂ (B F) where
  toMonoidHom := (Jacquet.complexCharacter (Plancherel.fieldNormUnits F)).comp (first F)
  isOpen_ker := by
    have h := (Plancherel.fieldNormUnits_isLocallyConstant F).comp_continuous
      (continuous_first (F := F))
    exact (h.comp (fun r : ℝ≥0ˣ => (Units.map
      (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom) r)).isOpen_fiber 1

/-- The inflated character `χ(a)|a|^s`. -/
def inducing (χ : Quasicharacter F) (s : ℂ) : Representation ℂ (B F) ℂ :=
  characterRepresentation ((χ.toMonoidHom *
    Shahidi.complexPower (Plancherel.fieldNormUnits F) s).comp (first F))

abbrev Sections (χ : Quasicharacter F) (s : ℂ) :=
  InductionTransport.Sections (halfModulus F) (inducing χ s)

/-- The normalized principal series acting by right translation. -/
def principalSeries (χ : Quasicharacter F) (s : ℂ) : Representation ℂ (G F) (Sections χ s) :=
  Induction.normalizedSmoothInduced (B F) (halfModulus F) (inducing χ s)

/-- Forget the two proofs of covariance and smoothness. -/
def sectionValue {χ : Quasicharacter F} {s : ℂ} (f : Sections χ s) : G F → ℂ := f.1.1

/-- A function belongs to the normalized smooth induction. -/
def IsSection (χ : Quasicharacter F) (s : ℂ) (f : G F → ℂ) : Prop :=
  ∃ v : Sections χ s, sectionValue v = f

/-- Open-cell test extended by zero across the closed cell. -/
def test (χ : Quasicharacter F) (s : ℂ) (φ : SchwartzBruhat F) (g : G F) : ℂ := by
  classical
  exact if hc : g 1 0 = 0 then 0 else
    let c := Units.mk0 (g 1 0) hc
    (χ c⁻¹ : ℂ) * TateRecovery.absPower c⁻¹ (s + 1) * φ ((↑c⁻¹ : F) * g 1 1)

variable [MeasurableSpace F] [BorelSpace F]

/-- The unnormalized integral before continuation. -/
def intertwine (μ : AdditiveHaarMeasure F) (f : G F → ℂ) (g : G F) : ℂ :=
  ∫ x, f (chart x * g) ∂μ.measure

/-- The Jacquet integral before continuation. -/
def omega (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F) (f : G F → ℂ) : ℂ :=
  ∫ b, f (chart b) * ψ.complex (-b) ∂μ.measure

/-- Smooth realization, uniqueness and exact normalized covariance of the chart test. -/
def TestModelStatement (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (χ : Quasicharacter F) (s : ℂ) : Prop :=
  (∀ f : G F → ℂ, IsSection χ s f ↔
    (∀ (a : Fˣ) (b : F) (g : G F), f (sl2Diag a * sl2Upper b * g) =
      (χ a : ℂ) * TateRecovery.absPower a (s + 1) * f g) ∧
    ∃ K : OpenSubgroup (G F), ∀ (k : K) (g : G F), f (g * k.val) = f g) ∧
  ∀ φ : SchwartzBruhat F, IsSection χ s (test χ s φ) ∧
    (∀ b, test χ s φ (chart b) = φ b) ∧
    ∀ f : G F → ℂ, IsSection χ s f → (∀ b, f (chart b) = φ b) → f = test χ s φ

end Langlands.Endoscopy.SL2
