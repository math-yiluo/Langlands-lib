import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalTest

/-! # Trace class for a tensor with a cuspidal finite factor -/

noncomputable section
set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.HarmonicAnalysis
open Langlands.Analysis.OperatorIdeals Langlands.Analysis

namespace Langlands.TraceFormula

open GlobalizationTensor
attribute [local instance] generalLinearTensorReductionIsAffine generalLinearTensorReductionSmooth

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

/-- One finite cuspidal factor suffices to obtain a trace class operator on the
full positive quotient whose range lies in the cuspidal space. -/
def KPCuspidalTensorTraceClassStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (n : ℕ), 0 < n →
    ∀ (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive GLₙ)
      (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ GLₙ)
      (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
      (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
      (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F GLₙ)).IsMulRightInvariant]
      (S : Finset (Langlands.Global.FinitePlace F))
      (Φ : ∀ v : Langlands.Global.FinitePlace F, SchwartzBruhat (FiniteLocalGL F n v))
      (a : ArchimedeanGL.SmoothCompactKernel F n) (v : Langlands.Global.FinitePlace F),
      v ∈ S → BaseChange.HasVanishingConstantTerms ⇑(Φ v) →
      ∃ h : Integrable (fullTest F n S Φ a) (Measure.haar : Measure (AdelicGroupPoints F GLₙ)),
        IsTraceClass (haarQuotientL2IntegratedAction F GLₙ T i hi I e hc Measure.haar _ h) ∧
        ∀ x, haarQuotientL2IntegratedAction F GLₙ T i hi I e hc Measure.haar _ h x ∈
          fullAEL2CuspidalSubmodule F GLₙ hPD hG T i hi I e hc

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem kpCuspidalTensorTraceClass : KPCuspidalTensorTraceClassStatement.{u} := by
  classical
  intro F _ _ n hn hPD hG T i hi _ I _ e hc _ S Φ a v hv hΦ
  let μG : Measure (AdelicGroupPoints F GLₙ) := Measure.haar
  let b := finiteTest F n S Φ
  let f := fullTest F n S Φ a
  let _ : MeasurableSpace (AdelicGL F n) := borel _
  have : BorelSpace (AdelicGL F n) := ⟨rfl⟩
  let _ : MeasurableSpace (InfiniteAdelicGL F n) := ArchimedeanGL.borelMeasurableSpace F n
  have : BorelSpace (InfiniteAdelicGL F n) := ArchimedeanGL.borelMeasurableSpace_borelSpace F n
  set φ := GeneralLinearGroupPoints.adelicHomeomorph F n
  have : (μG.map φ).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μG φ
  let pullCc : ArchimedeanGL.SmoothCompactKernel F n → CompactFiniteGLTest F n →
      C_c(AdelicGroupPoints F GLₙ, ℂ) := fun α β =>
    ⟨⟨fun g => adelicTestTensor F n α β (φ g),
      (CompactSmoothAdelicGLTest.continuous F n (CompactSmoothAdelicGLTest.tensor F n α β)).comp
        φ.continuous⟩,
      (CompactSmoothAdelicGLTest.hasCompactSupport F n
        (CompactSmoothAdelicGLTest.tensor F n α β)).comp_homeomorph φ.toHomeomorph⟩
  have hrad (a' : ArchimedeanGL.SmoothCompactKernel F n)
      (P : ProperRationalParabolic GLₙ) (x y : AdelicGroupPoints F GLₙ) :
      ∫ z, pullCc a' b (x * (z : AdelicGroupPoints F GLₙ) * y)
        ∂properParabolicHaarMeasure F GLₙ hPD hG P = 0 := by
    exact generalLinearRadicalIntegralVanishing F n hPD hG v (adelicTestTensor F n a' b)
      (CompactSmoothAdelicGLTest.continuous F n (CompactSmoothAdelicGLTest.tensor F n _ _))
      (CompactSmoothAdelicGLTest.hasCompactSupport F n (CompactSmoothAdelicGLTest.tensor F n _ _))
      (adelicTestTensor_finiteTest_twoBlock_vanishing F n S Φ a' v hv hΦ) P x y
  -- Keep the finite factor on the right of each convolution.
  obtain ⟨K, hK, -, N, α, α', -, hsum⟩ :=
    CompactSmoothAdelicGLTest.exists_eq_sum_convolution_subgroupIndicator F n (μG.map φ)
      a b Filter.univ_mem
  let e₀ := CompactFiniteGLTest.subgroupIndicator F n K hK
  let f₁ := fun l => pullCc (α l) e₀
  let f₂ := fun l => pullCc (α' l) b
  have hHS := generalLinearTensorCuspidalHilbertSchmidt_of_pos F n hn hPD hG T i hi I e hc
  choose hk hclass using fun l : Fin N =>
    groupSchemeFullL2TraceClass F GLₙ hPD hG T i hi I e hc (f₁ l) (f₂ l)
      (fun h => hHS (α l) e₀ h) (fun h => hHS (α' l) b h) (hrad (α' l))
  have hfconv : f = ∑ k, fun g => ∫ x, f₁ k x * f₂ k (x⁻¹ * g) ∂μG := by
    funext g
    rw [Finset.sum_apply]
    change adelicTestTensor F n a b (φ g) =
      ∑ l, ∫ x, pullCc (α l) e₀ x * pullCc (α' l) b (x⁻¹ * g) ∂μG
    rw [hsum (φ g)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 := Hecke.convolutionIntegral_comp_continuousMulEquiv φ μG
      (adelicTestTensor F n (α l) e₀) (adelicTestTensor F n (α' l) b) g
    rw [Hecke.convolutionIntegral, Hecke.convolutionIntegral] at h1
    exact h1.symm
  have hI : Integrable f μG := by
    rw [hfconv]
    exact integrable_finsetSum' _ fun k _ => hk k
  have hR : haarQuotientL2IntegratedAction F GLₙ T i hi I e hc μG f hI =
      ∑ k, haarQuotientL2IntegratedAction F GLₙ T i hi I e hc μG
        (fun g => ∫ x, f₁ k x * f₂ k (x⁻¹ * g) ∂μG) (hk k) := by
    change integratedIsometricAction μG (haarQuotientL2BoundedRightAction F GLₙ T i hi I e hc)
        (norm_haarQuotientL2BoundedRightAction F GLₙ T i hi I e hc)
        (haarQuotientL2Orbit_aestronglyMeasurable F GLₙ T i hi I e hc μG) f hI =
      ∑ k, integratedIsometricAction μG (haarQuotientL2BoundedRightAction F GLₙ T i hi I e hc)
        (norm_haarQuotientL2BoundedRightAction F GLₙ T i hi I e hc)
        (haarQuotientL2Orbit_aestronglyMeasurable F GLₙ T i hi I e hc μG)
        (fun g => ∫ x, f₁ k x * f₂ k (x⁻¹ * g) ∂μG) (hk k)
    rw [integratedIsometricAction_congr _ _ _ _ hfconv hI (hfconv ▸ hI),
      integratedIsometricAction_sum]
  have htc := operatorTrace_finsetSum (Finset.univ : Finset (Fin N)) (fun k =>
    haarQuotientL2IntegratedAction F GLₙ T i hi I e hc μG
      (fun g => ∫ x, f₁ k x * f₂ k (x⁻¹ * g) ∂μG) (hk k)) fun k _ => by
    exact hclass k
  refine ⟨hI, ?_, ?_⟩
  · rw [hR]
    exact htc.1
  · exact groupSchemeCuspidalImage F GLₙ hPD hG T i hi I e hc (pullCc a b) hI (hrad a)

end Langlands.TraceFormula
