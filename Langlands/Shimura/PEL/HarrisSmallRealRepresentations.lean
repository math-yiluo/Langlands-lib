import Langlands.Shimura.PEL.HarrisRealPairTransport
import Langlands.Shimura.PEL.HarrisSmallArchimedeanPair
import Langlands.Shimura.PEL.HarrisSmallRealTests

/-! # Real representations on a small Harris presentation -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal MeasureTheory _root_.Algebra
open scoped TensorProduct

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
local notation "C₀" => S.charts C

private theorem archimedeanTangent_iff (γ : ℝ → S.datum.archimedeanCentralizer C₀)
    (x : S.datum.complexLieAlgebra) :
    D.archimedeanTangent C (S.archimedeanCentralizerHomeomorph C ∘ γ) (S.complexLieEquiv x) ↔
      S.datum.archimedeanTangent C₀ γ x := by
  refine ⟨?_, S.archimedeanTangent_map C γ x⟩
  rintro ⟨h0, Y, hY, hd⟩
  let X := S.realLieEquiv.symm Y
  have hXY : S.realLieEquiv X = Y := S.realLieEquiv.apply_symm_apply Y
  refine ⟨(S.archimedeanCentralizerHomeomorph C).injective (h0.trans (map_one _).symm),
    X, S.complexLieEquiv.injective (hY.trans ?_), fun ℓ => ?_⟩
  · change (1 : ℂ) ⊗ₜ Y = S.complexLieEquiv ((1 : ℂ) ⊗ₜ X)
    rw [S.complexLieEquiv_tmul, hXY]
  · let e := S.rationalTensorEquiv ℝ
    have hcurve (t : ℝ) : e.symm
        (((S.archimedeanCentralizerHomeomorph C ∘ γ) t).val.realElement) =
        (γ t).val.realElement := by
      change e.symm ((S.pointEquiv ℝ (γ t).val).realElement) = _
      rw [S.pointEquiv_realElement, e.symm_apply_apply]
    have hderiv : e.symm Y.val = X.val := by
      rw [← hXY, S.realLieEquiv_val, e.symm_apply_apply]
    have h := hd (ℓ.comp e.symm.toLinearMap)
    change HasDerivAt (fun t => ℓ (e.symm
      (((S.archimedeanCentralizerHomeomorph C ∘ γ) t).val.realElement))) (ℓ (e.symm Y.val)) 0 at h
    simpa only [hcurve, hderiv] using h

/-- The point and Lie equivalences of the small presentation identify the Harris real pairs. -/
def realPairEquiv : RealPairEquiv S.datum C₀ D C where
  points := S.pointHomeomorph ℝ
  compact := S.archimedeanCentralizerHomeomorph C
  realLie := S.realLieEquiv
  complexLie := S.complexLieEquiv
  compact_val := S.archimedeanCentralizerHomeomorph_val C
  complexLie_real := S.complexLieEquiv_tmul 1
  exponential := S.pointEquiv_pointsExp C
  adjoint k x := S.complexLieEquiv_complexAdjoint k.val x
  tangent := S.archimedeanTangent_iff C

/-- Real representations on the small presentation have the original Hilbert space. -/
abbrev smallRepresentation (P : RealRepresentation D C) : RealRepresentation S.datum C₀ :=
  (S.realPairEquiv C).pullback P

/-- Transport a real representation from the small presentation to the original datum. -/
abbrev largeRepresentation (Q : RealRepresentation S.datum C₀) : RealRepresentation D C :=
  (S.realPairEquiv C).symm.pullback Q

theorem smallRepresentation_centralCharacter_iff (P : RealRepresentation D C)
    (χ : Subgroup.center G →* ℂˣ) :
    HasCentralCharacter σ₀ (S.smallRepresentation C P).linearAction (S.smallCharacter χ) ↔
      HasCentralCharacter σ P.linearAction χ := by
  constructor
  · intro h z x
    obtain ⟨z₀, rfl⟩ := S.centerEquiv.surjective z
    exact h z₀ x
  · intro h z x
    exact h (S.centerEquiv z) x

theorem smallRepresentation_unitary_iff (P : RealRepresentation D C) :
    (S.smallRepresentation C P).IsUnitaryOnNormOne ↔ P.IsUnitaryOnNormOne := by
  constructor
  · intro h g x y
    obtain ⟨g₀, rfl⟩ := S.normOneHomeomorph.surjective g
    exact h g₀ x y
  · intro h g x y
    exact h (S.normOneHomeomorph g) x y

/-- The same trace-class operator realizes the character on both presentations. -/
theorem smallRepresentation_hasTrace_iff (P : RealRepresentation D C)
    {χ : Subgroup.center G →* ℂˣ} (f : TestFunction σ χ) (μ : Measure (normOne σ)) (c : ℂ) :
    (S.smallRepresentation C P).HasTrace (S.smallMeasure μ) (S.smallTest f).toFun c ↔
      P.HasTrace μ f.toFun c := by
  let e := S.normOneHomeomorph
  have hm := S.normOneHomeomorph_measurePreserving μ
  have he := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  unfold RealRepresentation.HasTrace
  refine exists_congr fun T => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun x => ?_
  let k := fun g : normOne σ => f.toFun g.val • P.action g.val x
  change (Integrable (k ∘ e) (S.smallMeasure μ) ∧ T x = ∫ g, k (e g) ∂(S.smallMeasure μ)) ↔
    Integrable k μ ∧ T x = ∫ g, k g ∂μ
  rw [hm.integrable_comp_emb he, hm.integral_comp he k]

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
