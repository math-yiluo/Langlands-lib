import Langlands.Shimura.Unitary.HarrisClozelUnitaryRegularSupport
import Langlands.TraceFormula.DivisionLocalChartTopology
import Langlands.Representation.Archimedean.DixmierMalliavin

/-! # Split matching for tests in a division chart -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj TensorProduct

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
open Langlands.Global.AdelicFunctoriality Langlands.Shimura.KottwitzLocal Langlands.HarmonicAnalysis
open scoped PlaceFactor

variable [FiniteDimensional E A] [IsCMField F] (q : Langlands.Global.FinitePlace ℚ)
  (v : FinitePlacesAbove E q) (p : Langlands.Global.FinitePlace F)
  [hp : p.asIdeal.LiesOver v.1.asIdeal] (hs : FiniteUnitary.IsSplitPlace E F v.1)
  {Δ : Type} [DivisionRing Δ] [Algebra (FiniteCompletion F p) Δ]
  (t : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
  [TopologicalSpace Δ] [IsModuleTopology (FiniteCompletion F p) Δ] [IsTopologicalGroup Δˣ]

private local instance : MeasurableSpace Δˣ := borel _
private local instance : BorelSpace Δˣ := ⟨rfl⟩

local notation "Gp" => PlaceGroupPoints F Gd (.inr p)
local notation "Gp'" => PlaceGroupPoints F Gd (.inr (conjFinitePlace E p))
local notation "e" => finiteAlgebraLocalChartContinuousEquiv F A p t
local notation "θ" => divisionLocalInvolutionContinuous D p
local notation "s" => splitFactorContinuousEquiv (A := A) v.1 p hs
local notation "sU" => splitUnitaryFactorEquiv D v.1 p hs

/-- The two split tests in the same division chart, with the conjugate component
transported by the involution. -/
def splitChartProduct (φ : Fin 2 → SchwartzBruhat Δˣ) (y : (v.1.adicCompletion E ⊗[E] A)ˣ) : ℂ :=
  φ 0 (e (s y).1) * φ 1 (e (θ (s y).2))

/-- The convolution test on the unitary factor of the split place. -/
def splitChartConvolution (m : Measure Δˣ) [m.IsHaarMeasure] (φ : Fin 2 → SchwartzBruhat Δˣ)
    (u : (D.involution.baseChange (v.1.adicCompletion E)).unitary) : ℂ :=
  convolutionProduct m φ (e ((sU).symm u))

/-- Stable matching for a split pair in a common division chart and the convolution
in that chart, with the local Haar measures related by the two coordinate maps. -/
theorem isPlaceFactorStableMatching_splitChart {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hr : IsRegular F A a) {m₀ : Measure Gp} [m₀.IsHaarMeasure]
    {m₁ : Measure Gp'} [m₁.IsHaarMeasure] {m : Measure Δˣ} [m.IsHaarMeasure]
    (hθ : MeasurePreserving θ m₁ m₀) (he : MeasurePreserving e m₀ m)
    (φ : Fin 2 → SchwartzBruhat Δˣ) :
    IsPlaceFactorStableMatching D ha hr q v
      (Measure.map (s).symm (m₀.prod m₁)) (Measure.map sU m₀)
      (splitChartProduct D q v p hs t φ) (splitChartConvolution D q v p hs t m φ) := by
  let φ₀ : Gp → ℂ := φ 0 ∘ e
  let φ₁ : Gp' → ℂ := φ 1 ∘ (θ).trans e
  have hφ₀ : Continuous φ₀ := (φ 0).continuous.comp (e).continuous
  have hφ₁ : Continuous φ₁ := (φ 1).continuous.comp ((θ).trans e).continuous
  have hc₀ : HasCompactSupport φ₀ := (φ 0).hasCompactSupport.comp_homeomorph (e).toHomeomorph
  have hc₁ : HasCompactSupport φ₁ :=
    (φ 1).hasCompactSupport.comp_homeomorph ((θ).trans e).toHomeomorph
  have h₁ : φ₁ ∘ (θ).symm = φ 1 ∘ e := by
    funext x
    change φ 1 (e (θ ((θ).symm x))) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    rfl
  have hu : splitChartConvolution D q v p hs t m φ =
      fun x => Hecke.convolutionIntegral m₀ φ₀ (φ₁ ∘ (θ).symm) ((sU).symm x) := by
    funext x
    unfold φ₀
    rw [h₁, Hecke.convolutionIntegral_comp_continuousMulEquiv e m₀ (φ 0) (φ 1), he.map_eq]
    rfl
  rw [hu]
  intro y₀ hy₀ rD rU gU hgU
  exact isPlaceFactorStableMatching_split D p ha hr q v hs hθ φ₀ φ₁ hφ₀ hφ₁ hc₀ hc₁
    hy₀ rD rU gU hgU

/-- The convolution in the selected component of a rational local point is the
convolution evaluated at its projection to the chart. -/
theorem splitChartConvolution_projection {k : ℕ} (σ : Fin k ≃ FinitePlacesAbove E q) (i : Fin k)
    [hi : p.asIdeal.LiesOver (σ i).1.asIdeal] (hiS : FiniteUnitary.IsSplitPlace E F (σ i).1)
    (m : Measure Δˣ) [m.IsHaarMeasure] (φ : Fin 2 → SchwartzBruhat Δˣ)
    (u : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q)) :
    splitChartConvolution D q (σ i) p hiS t m φ (placeFactorsUnitaryEquiv D q σ u i) =
      convolutionProduct m φ (splitUnitaryProjection D q σ i p hiS t u) := rfl

end Langlands.Shimura.HarrisClozel
