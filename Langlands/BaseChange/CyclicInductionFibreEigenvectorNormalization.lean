import Langlands.BaseChange.CyclicInductionFibreNormalizationReduction
import Langlands.BaseChange.CyclicInductionAlgebraFactorCovariance
import Langlands.TraceFormula.CyclicInductionLocalMatching

/-! # The eigenvector normalization of the fibre trace identity -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Automorphic Global Global.AdelicFunctoriality JacquetLanglands Langlands.Unramified
open MeasureTheory HarmonicAnalysis
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Global.CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open scoped NumberField FiniteExtension TensorProduct

universe u v

private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance {K : Type} [Field K] [NumberField K] {n : ℕ}
    {p : FinitePlace K} (Q : LocalRealization K n p) : AddCommGroup Q.Space :=
  Submodule.addCommGroup _

open Langlands.QuotientIntegration Langlands.TraceFormula

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d m : ℕ} (σ : E ≃ₐ[F] E)

private theorem eigenvector_ratio (hσ : IsCyclicAlgebra σ d) {e e' : E}
    (he : e ≠ 0) (he' : e' ≠ 0) {aSign : E} (hSign : aSign ≠ 0)
    (hEig : σ e = aSign * e) (hEig' : σ e' = aSign * e') :
    ∃ a : Fˣ, e' = algebraMap F E (a : F) * e := by
  have hFix : σ (e' / e) = e' / e := by
    rw [map_div₀, hEig, hEig', mul_div_mul_left _ _ hSign]
  obtain ⟨a, ha⟩ := hσ.2.2.2.2 _ hFix
  have ha₀ : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact (div_ne_zero he' he) ha.symm
  exact ⟨Units.mk0 a ha₀, by rw [Units.val_mk0, ha, div_mul_cancel₀ _ he]⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [FiniteDimensional F E]

section Matching

variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

omit [FiniteDimensional F E] in
private theorem matching_of_scaledEigenvector (b : Module.Basis (Fin d) F E)
    (κ : Fˣ →* Circle) (e : E) (a : Fˣ) (μG : Measure (GeneralLinear (m * d) F))
    (μH : Measure (GeneralLinear m E)) (φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ)
    (h : AreKappaMatching b κ σ (algebraMap F E (a : F) * e) μG μH φ f) :
    AreKappaMatching b κ σ e μG μH φ (fun g => (κ a : ℂ)⁻¹ * f g) := by
  intro γ hReg μTH _ _ μTG _ _ νH νG hH hG hC
  have hScale : inductionTransferFactor b κ σ (algebraMap F E (a : F) * e) γ =
      (κ a : ℂ) * inductionTransferFactor b κ σ e γ := by
    simp only [← algebraInductionTransferFactor_eq_inductionTransferFactor]
    exact algebraInductionTransferFactor_scaleEigenvector
      (LocalField.residueNormalizedAbsoluteValue F) b κ σ e a γ
  have hγ := h γ hReg μTH μTG νH νG hH hG hC
  rw [hScale, mul_assoc] at hγ
  rw [Langlands.TraceFormula.orbitalIntegral_const_mul, ← hγ, ← mul_assoc,
    inv_mul_cancel₀ (Circle.coe_ne_zero (κ a)), one_mul]

end Matching

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  {n r : ℕ} (hn : n + 1 = (r + 1) * d) (p : FinitePlace K) (w : FinitePlace L)
  (φ : p.adicCompletion K ≃+* F) (θ : E ≃+* w.adicCompletion L)
  (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle)

set_option maxHeartbeats 3200000 in
/-- The fibre trace identity can use any nonzero eigenvector of the sign
required by the upper rank. Changing the eigenvector rescales the lower
coefficients by the character of the ratio in the base field. -/
def CyclicInductionFibreEigenvectorNormalizationStatement : Prop :=
  IsCyclicAlgebra σ d →
  ∀ (e e' : E), e ≠ 0 → e' ≠ 0 →
    σ e = (-1) ^ ((r + 1) * (d - 1)) * e →
    σ e' = (-1) ^ ((r + 1) * (d - 1)) * e' →
  ∀ Reference : (T : CuspidalOperatorRealization L r) → CuspidalSpectralPresentation.{0, 0} T → Prop,
    CyclicInductionFibreTraceData hn p w φ θ b κ σ e Reference →
    CyclicInductionFibreTraceData hn p w φ θ b κ σ e' Reference

set_option maxHeartbeats 4200000 in
theorem cyclicInductionFibreEigenvectorNormalization :
    CyclicInductionFibreEigenvectorNormalizationStatement σ hn p w φ θ b κ := by
  intro hσ e e' he he' hEig hEig' Reference hData
  let := LocalFieldTopology.generalLinear_t2Space F ((r + 1) * d)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F ((r + 1) * d)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F ((r + 1) * d)
  let := LocalFieldTopology.generalLinear_t2Space E (r + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
  let : MeasurableSpace (GeneralLinear ((r + 1) * d) F) := borel _
  let : BorelSpace (GeneralLinear ((r + 1) * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  let : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  obtain ⟨u, rfl⟩ := eigenvector_ratio σ hσ he he'
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hEig hEig'
  obtain ⟨μG, hμG, μH, hμH, T, P, hP, hRef, I, ρ, Q, hQ, a, a₀, hInj, hQI, hEuler,
    hGalois, hEqual, ha₀, J, Ξ, D, hD, A, c, hInj', hA, hTrace⟩ := hData
  let z : ℂ := κ u
  have hz : z ≠ 0 := Circle.coe_ne_zero _
  refine ⟨μG, hμG, μH, hμH, T, P, hP, hRef, I, ρ, Q, hQ, a, a₀, hInj, hQI, hEuler,
    hGalois, hEqual, ha₀, J, Ξ, D, hD, A, (fun j => z * c j), hInj', hA, ?_⟩
  intro Φ f hReg hSupp hMatch
  let f' := z⁻¹ • f
  have hSupp' (g : GeneralLinear (r + 1) E) (hg : f' g ≠ 0) :
      IsRegularSemisimple (restrictionEmbedding b (r + 1) g) := by
    apply hSupp g
    intro hg₀
    exact hg (by change z⁻¹ * f g = 0; rw [hg₀, mul_zero])
  have hMatch' : AreKappaMatching b κ σ e μG μH Φ f' :=
    matching_of_scaledEigenvector σ b κ e u μG μH Φ f hMatch
  obtain ⟨s, hL, hR⟩ := hTrace Φ f' hReg hSupp' hMatch'
  refine ⟨z * s, (hL.mul_left z).congr_fun fun i => ?_, (hR.mul_left z).congr_fun fun j => ?_⟩
  · let τ := Character.distribution μH (presentationComponentVia (Q i) w θ) (hQ i)
    change a i * τ f = z * (a i * τ f')
    rw [show τ f' = z⁻¹ * τ f from map_smul τ z⁻¹ f]
    calc
      a i * τ f = (z * z⁻¹) * (a i * τ f) := by rw [mul_inv_cancel₀ hz, one_mul]
      _ = z * (a i * (z⁻¹ * τ f)) := by ring
  · exact mul_assoc _ _ _

end Langlands.BaseChange

