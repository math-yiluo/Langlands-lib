import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Shimura.PEL.HarrisKottwitzPseudoStabilizationHilbertUniverse
import Langlands.Shimura.PEL.HarrisKottwitzPseudoStabilizationSmall
import Langlands.Shimura.PEL.HarrisSmallSpectralComparison
import Langlands.Shimura.PEL.HarrisSmallStableClassMeasures

/-! # Reduction of Harris pseudo-stabilization to the covolume inputs -/

noncomputable section

open Algebra NumberField MeasureTheory Langlands.Global

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

omit [FiniteDimensional L W] in
/-- In Hilbert universe zero, a small presentation suffices for the centrally covariant
comparison. -/
theorem HarrisKottwitzCentrallyCovariantComparison.of_smallData
    (S : PEL.HarrisSmallUnitaryData D)
    (hs : HarrisKottwitzCentrallyCovariantComparison.{0,0,0,a,0}
      S.datum (S.charts C) (S.smallCoefficient ρ)) :
    HarrisKottwitzCentrallyCovariantComparison.{u,v,w,a,0} D C ρ := by
  intro hD hr hρ χ hχ μ hμ _ U _ _ π hπa hπi f₁ f₂ hf₁ hf₂ hstable hvan r P hsep
    hP hcover t₁ t₂ ht₁ ht₂
  classical
  let : Module.Finite ℚ A := D.finite_rat
  let : Module.Finite ℚ S.algebra := S.datum.finite_rat
  let : μ.IsHaarMeasure := hμ
  let C₀ := S.charts C
  let P₀ (j : Fin r) : RealRepresentation.{0,0,0,0} S.datum C₀ :=
    S.smallRepresentation C (P j)
  have hr₀ : 3 ≤ n ∨ ∃ τ, τ ≠ C₀.distinguished := by
    rcases hr with hr | ⟨τ, hτ⟩
    · exact Or.inl hr
    · refine Or.inr ⟨S.realEmbeddingEquiv.symm τ, ?_⟩
      intro he
      apply hτ
      rw [← S.realEmbeddingEquiv_charts_distinguished C, ← he, Equiv.apply_symm_apply]
  have hμ₀ : (S.smallMeasure μ).IsHaarMeasure := inferInstance
  have hχ₀ := S.smallCoefficient_hasCentralCharacter ρ hχ
  have hπ₀a : Langlands.IsAdmissible (S.smallFiniteRepresentation π) :=
    Langlands.isAdmissible_comp_continuousMulEquiv π S.finiteAdelicHomeomorph hπa
  have hπ₀i : (S.smallFiniteRepresentation π).IsIrreducible :=
    (Langlands.isIrreducible_comp_continuousMulEquiv_iff π S.finiteAdelicHomeomorph).mpr hπi
  have hsum := hs (S.isDivision_iff.mpr hD) hr₀ (S.smallCoefficient_irreducible ρ hρ)
    (S.smallCharacter χ) hχ₀ (S.smallMeasure μ) hμ₀
    (harrisKottwitzStableClassMeasures S.datum C₀ (S.smallMeasure μ) hμ₀)
    (S.smallFiniteRepresentation π) hπ₀a hπ₀i (S.smallTest f₁) (S.smallTest f₂)
    (S.smallTest_isCentrallyCovariant f₁ hf₁) (S.smallTest_isCentrallyCovariant f₂ hf₂)
  have hstable₀ (γ) (hγ : IsSemisimple S.datum C₀ γ)
      (N : StableClassMeasures S.datum C₀ (S.smallMeasure μ) γ) (hN : N.densityScale = 1) :
      stableOrbitalIntegral S.datum C₀ N (S.smallTest f₁).toFun =
        stableOrbitalIntegral S.datum C₀ N (S.smallTest f₂).toFun := by
    have hγ' := (S.isSemisimple_pointEquiv_iff C γ).mpr hγ
    have he := hstable (S.pointEquiv ℝ γ) hγ' (S.largeNormalizedStableClassMeasures C μ N hN) hN
    rw [S.stableOrbitalIntegral_largeNormalizedStableClassMeasures C μ N hN f₁.toFun,
      S.stableOrbitalIntegral_largeNormalizedStableClassMeasures C μ N hN f₂.toFun] at he
    exact he
  have hzero Q (hQ : HasCentralCharacter S.datum.rationalInvolution Q.linearAction
      (S.smallCharacter χ)⁻¹) (hdual : ¬ HasDualInfinitesimalCharacter S.datum C₀
      (S.smallCoefficient ρ) Q) :
      Q.HasTrace (S.smallMeasure μ) (S.smallTest f₁).toFun 0 ∧
        Q.HasTrace (S.smallMeasure μ) (S.smallTest f₂).toFun 0 := by
    rw [← S.smallCharacter_inv] at hQ
    obtain ⟨h₁, h₂⟩ := hvan (S.largeRepresentation C Q)
      ((S.largeRepresentation_centralCharacter_iff C Q χ⁻¹).mpr hQ)
      (fun hh => hdual ((S.largeRepresentation_dualInfinitesimalCharacter_iff C Q ρ).mp hh))
    exact ⟨(S.largeRepresentation_hasTrace_iff C Q f₁ μ 0).mp h₁,
      (S.largeRepresentation_hasTrace_iff C Q f₂ μ 0).mp h₂⟩
  have hsep₀ : Pairwise fun j k => ¬ (P₀ j).IsInfinitesimallyEquivalent (P₀ k) :=
    fun j k hjk he => hsep hjk ((S.smallRepresentation_infinitesimallyEquivalent_iff C
      (P j) (P k)).mp he)
  have hP₀ (j) : (P₀ j).IsUnitaryOnNormOne ∧ HasCentralCharacter S.datum.rationalInvolution
      (P₀ j).linearAction (S.smallCharacter χ)⁻¹ := by
    refine ⟨(S.smallRepresentation_unitary_iff C (P j)).mpr (hP j).1, ?_⟩
    rw [← S.smallCharacter_inv]
    exact (S.smallRepresentation_centralCharacter_iff C (P j) χ⁻¹).mpr (hP j).2
  have hcover₀ Q (hQ : HasCentralCharacter S.datum.rationalInvolution Q.linearAction
      (S.smallCharacter χ)⁻¹) (hdual : HasDualInfinitesimalCharacter S.datum C₀
      (S.smallCoefficient ρ) Q)
      (hm : automorphicMultiplicity S.datum C₀ Q (S.smallFiniteRepresentation π) ≠ 0) :
      ∃ j, Q.IsInfinitesimallyEquivalent (P₀ j) := by
    rw [← S.smallCharacter_inv] at hQ
    obtain ⟨j, hj⟩ := hcover (S.largeRepresentation C Q)
      ((S.largeRepresentation_centralCharacter_iff C Q χ⁻¹).mpr hQ)
      ((S.largeRepresentation_dualInfinitesimalCharacter_iff C Q ρ).mpr hdual)
      (fun hz => hm ((S.largeRepresentation_automorphicMultiplicity C Q π).symm.trans hz))
    exact ⟨j, (S.largeRepresentation_infinitesimallyEquivalent_iff C Q (P j)).mp hj⟩
  have he := hsum hstable₀ hzero r P₀ hsep₀ hP₀ hcover₀ t₁ t₂
    (fun j => (S.smallRepresentation_hasTrace_iff C (P j) f₁ μ (t₁ j)).mpr (ht₁ j))
    (fun j => (S.smallRepresentation_hasTrace_iff C (P j) f₂ μ (t₂ j)).mpr (ht₂ j))
  simpa only [P₀, S.automorphicMultiplicity_small C π] using he

/-- Inner-twist covolume invariance and finite congruence-volume order independence
imply the Harris pseudo-stabilization statement. -/
def HarrisKottwitzPseudoStabilizationFromCovolumes : Prop :=
  UnitarySimilitudeInnerTwistCovolumeStatement →
  SimilitudeCongruenceVolumeOrderIndependenceStatement →
  HarrisKottwitzPseudoStabilizationStatement.{u,v,w,a,h} D C ρ

theorem harrisKottwitzPseudoStabilization_fromCovolumes :
    HarrisKottwitzPseudoStabilizationFromCovolumes.{u,v,w,a,h} D C ρ := by
  intro hcovol horders
  let S := PEL.HarrisSmallUnitaryData.ofFinite D
  apply HarrisKottwitzPseudoStabilizationStatement.of_smallHilbert D C ρ
  apply HarrisKottwitzPseudoStabilizationStatement.of_centrallyCovariant D C ρ
  exact HarrisKottwitzCentrallyCovariantComparison.of_smallData D C ρ S
    (harrisKottwitzCentrallyCovariantComparison_small S.datum (S.charts C)
      (S.smallCoefficient ρ) hcovol horders)

end Langlands.Shimura.KottwitzReal
