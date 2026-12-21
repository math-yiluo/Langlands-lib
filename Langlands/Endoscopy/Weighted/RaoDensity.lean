import Langlands.Endoscopy.Weighted.DensityCoupling
import Langlands.LocalField.ResidueNormalization

/-! # The square root polynomial density in unipotent orbit coordinates -/

noncomputable section
open Classical MeasureTheory Langlands.LocalField
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

variable {ι : Type} {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- With the scalar of the orbit formula absorbed in the Haar measure,
only the open domain and the polynomial remain. -/
def raoDensity (O : Set (ι → F)) (P : MvPolynomial ι F) : (ι → F) → ℝ≥0∞ :=
  O.indicator fun x => ENNReal.ofReal
    (Real.sqrt (residueNormalizedAbsoluteValue F (MvPolynomial.eval x P)))

/-- The support is allowed to expand under just one scalar dilation.
The polynomial itself need not be homogeneous. -/
def RaoDilationStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ι : Type} [Fintype ι] [Nonempty ι] (dx : Measure (ι → F)) [dx.IsAddHaarMeasure]
    (O : Set (ι → F)) (P : MvPolynomial ι F), IsOpen O → (∃ x ∈ O, MvPolynomial.eval x P ≠ 0) →
    (∃ a : F, 1 < ‖a‖ ∧ Set.MapsTo (fun x => a • x) O O) →
      dx.withDensity (raoDensity O P) Set.univ = ∞

/-- The density and the auxiliary volume meet the hypotheses for sections,
including a separate normalization on a space of dimension zero. -/
def RaoSectionDataStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ι κ : Type} [Fintype ι] [Fintype κ] (dx : Measure (ι → F)) [dx.IsAddHaarMeasure]
    (τ : Measure (κ → F)) [τ.IsAddHaarMeasure] (O : Set (ι → F)) (P : MvPolynomial ι F),
    IsOpen O → (∃ x ∈ O, MvPolynomial.eval x P ≠ 0) →
    (Nonempty ι → Nonempty κ ∧ ∃ a : F, 1 < ‖a‖ ∧ Set.MapsTo (fun x => a • x) O O) →
    (IsEmpty ι → IsEmpty κ ∧ ∀ x, raoDensity O P x = τ Set.univ) →
    let d := raoDensity O P
    let ν := dx.withDensity d
    Measurable d ∧ (Set.range d).Countable ∧ SigmaFinite ν ∧ (∀ᵐ x ∂ν, x ∈ O) ∧
    ν Set.univ = (dx.prod τ) Set.univ ∧ ∀ T : Set (ι → F), IsCompact T →
      ν.restrict T = (dx.restrict T).withDensity d ∧
      ∃ K : Set (κ → F), IsCompact K ∧ (∀ x ∈ T, d x ≤ τ K) ∧
        ((∀ z, τ {z} = 0) ∨ (∀ x ∈ T, d x = τ K))

def RaoDensityStatement : Prop := RaoDilationStatement.{t} ∧ RaoSectionDataStatement.{t}

end Langlands.Endoscopy.Weighted.Unramified
