import Langlands.Shimura.PEL.HarrisSmallOrbitalClasses
import Langlands.Shimura.PEL.HarrisSmallRealTests
import Langlands.Shimura.PEL.HarrisTraceDensityTransportBetweenFields
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-!
# Orbital measures under change of Harris presentation

The centralizer and left coset space are transported by the norm-one group
isomorphism. The transported orbital measures have the same trace density.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal MeasureTheory MeasureTheory.Measure _root_.Algebra
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ₀" => S.datum.rationalInvolution
local notation "σ" => D.rationalInvolution
local notation "G₀" => AlgebraInvolution.Points σ₀ ℝ
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "Places₀" => (S.realField →+* ℝ)
local notation "Places" => (E →+* ℝ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "s₀" => harrisArchimedeanInvolution n Places₀
  (HarrisSignatureCharts.distinguished (S.charts C))
local notation "s" => harrisArchimedeanInvolution n Places C.distinguished

omit [IsScalarTower E F A] in
private theorem mem_sliceCentralizer_normOneHomeomorph_iff
    (γ : G₀) (x : normOne σ₀) :
    S.normOneHomeomorph x ∈ sliceCentralizer D (S.pointEquiv ℝ γ) ↔
      x ∈ sliceCentralizer S.datum γ := by
  simp only [sliceCentralizer, mem_twistedCentralizer, MonoidHom.id_apply,
    ← S.normOneHomeomorph_normalized γ, ← map_inv, ← map_mul,
    S.normOneHomeomorph.injective.eq_iff]

/-- Restriction of the norm-one comparison to the centralizer of the normalized point. -/
def sliceCentralizerHomeomorph (γ : G₀) :
    sliceCentralizer S.datum γ ≃ₜ* sliceCentralizer D (S.pointEquiv ℝ γ) :=
  subgroupContinuousMulEquiv S.normOneHomeomorph _ _
    (S.mem_sliceCentralizer_normOneHomeomorph_iff γ)

/-- The left coset homeomorphism sends the class of `x` to the class of its image. -/
def orbitalQuotientHomeomorph (γ : G₀) :
    orbitalQuotient S.datum γ ≃ₜ orbitalQuotient D (S.pointEquiv ℝ γ) :=
  Homeomorph.Quotient.congr S.normOneHomeomorph.toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ sliceCentralizer S.datum γ ↔
      S.normOneHomeomorph y * (S.normOneHomeomorph x)⁻¹ ∈ sliceCentralizer D (S.pointEquiv ℝ γ)
    rw [← map_inv, ← map_mul, S.mem_sliceCentralizer_normOneHomeomorph_iff γ])

omit [IsScalarTower E F A] [IsScalarTower ℚ E A] in
private theorem realMatrixPlacesEquiv_involution (X : Places₀ → Mat) :
    S.realMatrixPlacesEquiv (s₀ X) = s (S.realMatrixPlacesEquiv X) := by
  funext τ
  have hτ : S.realEmbeddingEquiv.symm τ = (S.charts C).distinguished ↔
      τ = C.distinguished := by
    rw [Equiv.symm_apply_eq, S.realEmbeddingEquiv_charts_distinguished C]
  change signatureAdjoint n (if S.realEmbeddingEquiv.symm τ = (S.charts C).distinguished
      then n - 1 else n) (X (S.realEmbeddingEquiv.symm τ)) =
    signatureAdjoint n (if τ = C.distinguished then n - 1 else n) (X (S.realEmbeddingEquiv.symm τ))
  rw [hτ]

private theorem realMatrixPlacesEquiv_map_skewCommutant (γ : G₀) :
    (skewCommutant s₀ (pointMatrices S.datum (S.charts C) γ)).map
        S.realMatrixPlacesEquiv.toLinearMap =
      skewCommutant s (pointMatrices D C (S.pointEquiv ℝ γ)) := by
  let e := S.realMatrixPlacesEquiv
  let m₀ := pointMatrices S.datum (S.charts C) γ
  let m := pointMatrices D C (S.pointEquiv ℝ γ)
  have hmem (X : Places₀ → Mat) :
      e X ∈ skewCommutant s m ↔ X ∈ skewCommutant s₀ m₀ := by
    change (s (e X) = -e X ∧ e X * m = m * e X) ↔ (s₀ X = -X ∧ X * m₀ = m₀ * X)
    have hm : e m₀ = m := S.realMatrixPlacesEquiv_pointMatrices C γ
    have hs : e (s₀ X) = s (e X) := S.realMatrixPlacesEquiv_involution C X
    simp only [← hs, ← hm, ← map_neg, ← map_mul, e.injective.eq_iff]
  ext Y
  obtain ⟨X, rfl⟩ := e.surjective Y
  rw [hmem]
  constructor
  · rintro ⟨Z, hZ, hZX⟩
    obtain rfl : Z = X := e.injective hZX
    exact hZ
  · exact fun hX => ⟨X, hX, rfl⟩

omit [IsScalarTower E F A] [IsScalarTower ℚ E A] in
private theorem realMatrixPlacesEquiv_trace (X Y : Places₀ → Mat) :
    productMatrixTraceForm (I := Places) (S.realMatrixPlacesEquiv X) (S.realMatrixPlacesEquiv Y) =
      productMatrixTraceForm (I := Places₀) X Y := by
  simp only [productMatrixTraceForm_apply, realMatrixPlacesEquiv_apply]
  exact Equiv.sum_comp S.realEmbeddingEquiv.symm (fun τ => (Matrix.trace (X τ * Y τ)).re)

variable [Module.Finite ℚ A] [Module.Finite ℚ S.algebra]

set_option maxHeartbeats 600000 in
/-- Transport a pair of orbital measures without changing the trace-density scale. -/
def largeOrbitalMeasures (μ : Measure (normOne σ)) {c : ℝ} (γ : G₀)
    (O : OrbitalMeasures S.datum (S.charts C) (S.smallMeasure μ) γ c) :
    OrbitalMeasures D C μ (S.pointEquiv ℝ γ) c := by
  let e := S.normOneHomeomorph
  let eH := S.sliceCentralizerHomeomorph γ
  let eQ := S.orbitalQuotientHomeomorph γ
  letI : IsHaarMeasure O.centralizer := O.haar
  letI : IsMulRightInvariant O.centralizer := O.rightInvariant
  have hdensity : HasTraceDensity (O.centralizer.map eH)
      (fun x => pointMatrices D C x.val.val)
      (skewCommutant s (pointMatrices D C (S.pointEquiv ℝ γ))) c :=
    HasTraceDensity.map_of_algEquiv_betweenFields eH.toHomeomorph S.realMatrixPlacesEquiv
      (S.realMatrixPlacesEquiv_map_skewCommutant C γ)
      (fun x => (S.realMatrixPlacesEquiv_pointMatrices C x.val.val).symm)
      (S.realMatrixPlacesEquiv_trace) O.normalizedDensity
  have hcompat := isCompatible_map_equiv e _ _ eH (fun _ => rfl) eQ (fun _ => rfl)
    (S.smallMeasure μ) O.centralizer O.quotient O.compatible
  have hμ : (S.smallMeasure μ).map e = μ := (S.normOneHomeomorph_measurePreserving μ).map_eq
  rw [hμ] at hcompat
  exact {
    centralizer := O.centralizer.map eH
    haar := eH.isHaarMeasure_map O.centralizer
    rightInvariant := isMulRightInvariant_map eH O.centralizer
    normalizedDensity := hdensity
    quotient := O.quotient.map eQ
    compatible := hcompat }

omit [IsScalarTower E F A] [Module.Finite ℚ A] [Module.Finite ℚ S.algebra] in
private theorem orbitalTest_pointEquiv (γ : G₀) (f : G → ℂ) :
    orbitalTest D (S.pointEquiv ℝ γ) f ∘ S.normOneHomeomorph =
      orbitalTest S.datum γ (f ∘ S.pointEquiv ℝ) := by
  funext x
  change f (scalarPoint σ (scale σ (S.pointEquiv ℝ γ)) * S.pointEquiv ℝ x.val) =
    f (S.pointEquiv ℝ (scalarPoint σ₀ (scale σ₀ γ) * x.val))
  rw [map_mul, S.pointEquiv_scalarPoint, S.scale_pointEquiv]

set_option maxHeartbeats 600000 in
theorem orbitalIntegral_largeOrbitalMeasures (μ : Measure (normOne σ)) {c : ℝ}
    (γ : G₀) (O : OrbitalMeasures S.datum (S.charts C) (S.smallMeasure μ) γ c) (f : G → ℂ) :
    orbitalIntegral (normalized σ (S.pointEquiv ℝ γ))
        (S.largeOrbitalMeasures C μ γ O).quotient (orbitalTest D (S.pointEquiv ℝ γ) f) =
      orbitalIntegral (normalized σ₀ γ) O.quotient (orbitalTest S.datum γ (f ∘ S.pointEquiv ℝ)) := by
  let eQ := (S.orbitalQuotientHomeomorph γ).toMeasurableEquiv
  let f' := orbitalTest D (S.pointEquiv ℝ γ) f
  let f₀ := orbitalTest S.datum γ (f ∘ S.pointEquiv ℝ)
  let g' := twistedOrbitFunction (MonoidHom.id _) (normalized σ (S.pointEquiv ℝ γ)) f'
  let g₀ := twistedOrbitFunction (MonoidHom.id _) (normalized σ₀ γ) f₀
  change (∫ q, g' q ∂O.quotient.map eQ) = ∫ q, g₀ q ∂O.quotient
  rw [integral_map_equiv eQ]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    change f' ((S.normOneHomeomorph x)⁻¹ * normalized σ (S.pointEquiv ℝ γ) *
        S.normOneHomeomorph x) = f₀ (x⁻¹ * normalized σ₀ γ * x)
    rw [← S.normOneHomeomorph_normalized γ, ← map_inv, ← map_mul, ← map_mul]
    exact congrFun (S.orbitalTest_pointEquiv γ f) _

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
