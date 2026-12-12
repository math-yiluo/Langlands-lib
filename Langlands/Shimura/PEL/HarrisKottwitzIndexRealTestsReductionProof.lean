import Langlands.Representation.RealReductive.KFiniteLaplacian
import Langlands.Shimura.PEL.HarrisCohomologyInfinitesimalCharacterProof
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientCentre
import Langlands.Shimura.PEL.HarrisKottwitzIndexInfinitesimal
import Langlands.Shimura.PEL.HarrisKottwitzIndexRealTestsReductionStatement
import Langlands.Shimura.PEL.HarrisKottwitzIndexTestOrbital
import Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration

/-! # Proof of the reduction of the Harris real tests -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Algebra Langlands.Archimedean Langlands.LinearLieGroup
open Langlands.Analysis.OperatorIdeals
open Langlands.RealReductive Langlands.RealReductive.Bridge
open scoped TensorProduct ContDiff Manifold Langlands.RealReductive

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem hasTraceOn_smul {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {π : G →* (V →L[ℂ] V)} {J : Subgroup G} [MeasurableSpace J] [BorelSpace J]
    {μ : Measure J} {f : G → ℂ} {c : ℂ} (h : HasTraceOn π J μ f c) (a : ℂ) :
    HasTraceOn π J μ (a • f) (a * c) := by
  obtain ⟨T, hT, hTc, hTx⟩ := h
  refine ⟨a • T, isTraceClass_smul a T hT, by rw [operatorTrace_smul a T hT, hTc], ?_⟩
  intro x
  obtain ⟨hi, hx⟩ := hTx x
  have heq : (fun g : J => (a • f) (g : G) • π g x) =
      fun g : J => a • (f g • π g x) := by
    funext g
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [heq]
  exact ⟨hi.smul a, by rw [_root_.smul_apply, hx, integral_smul]⟩

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "ι" => harrisNormOnePairInclusion D C
local notation "σ₀" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ₀ ℝ
local notation "G₁" => ↥(normOne σ₀)
local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C
local notation "ξ" => (ℂ ⊗[L] W)

private theorem harrisEulerPoincare_eq_zero_of_offCharacter
    (hirr : IsIrreducibleCoefficient D ρ)
    {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter σ₀ (D.coefficientRepresentation ρ) χ)
    (P : RealRepresentation.{u,v,w,h} D C)
    (hP : HasCentralCharacter σ₀ P.linearAction χ⁻¹)
    (hoff : ¬ HasDualInfinitesimalCharacter D C ρ P) : eulerPoincare D C ρ P = 0 := by
  have hinf := harrisFinitePartInfinitesimalCharacter D C χ⁻¹ P hP
  have hcoh := harrisCohomologyInfinitesimalCharacter D C ρ hirr χ hχ P hP hinf
  unfold eulerPoincare
  apply Finset.sum_eq_zero
  intro q _
  let : Subsingleton (relativeCohomology D C ρ P q) :=
    not_nontrivial_iff_subsingleton.mp (mt (hcoh q) hoff)
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

set_option maxHeartbeats 12000000 in
/-- The two norm-one trace formulas give Kottwitz's index and Euler–Poincaré
tests on the real similitude group. -/
theorem harrisKottwitzIndexRealTestsReduction :
    HarrisKottwitzIndexRealTestsReductionStatement.{u,v,w,a,h} D C ρ := by
  classical
  let : Module.Finite ℚ A := D.finite_rat
  let := moduleNormedRing (SimilitudeAmbient A)
  let := moduleNormedAlgebra (SimilitudeAmbient A)
  let := (S).expChartedSpace
  intro hEP hIndex hX3 hLimit hScope hGrading hPair hRep hCoeff hModules hCohomology hType hChar
    hOrb hExtend hirr hr
  obtain ⟨χ, hχ⟩ := hasCentralCharacter_coefficientRepresentation D C ρ hirr
  obtain ⟨hconn, htop, hzero⟩ := hScope hr
  obtain ⟨e, H, he, htensor, had, hk, hzeroLie⟩ := hGrading hr
  obtain ⟨eK, eL, heK, heL, heKLie, heAd, heLt, heExp⟩ := hPair hr e htensor had hk hzeroLie
  let iK := (ι).groupHom.comp eK.toMonoidHom
  let iL := (ι).lieHom.comp eL.toLieHom
  obtain ⟨hModule, hCoeffModule⟩ := hModules iK iL (harrisNormOneRealDirection D C)
    heK heLt heExp
  obtain ⟨F₀, e₀, hfd, hact, hwhole, κF, dF, hHC_F⟩ := hCoeff
  let : FiniteDimensional ℂ F₀.toFrechet.Space := hfd
  obtain ⟨eF, _, hFK, hFL⟩ := hCoeffModule F₀ e₀ hfd hact hwhole κF dF hHC_F
  have hν (g : (R).zeroGroup) : multiplier σ₀ g.val = 1 := by
    let x : G := g.val
    have hg : x ∈ (R).zeroGroup := g.property
    rw [show (R).zeroGroup = normOne σ₀ from zeroGroup_eq_normOne σ₀ (D.realPositiveKottwitzHom C),
      normOne_eq_multiplier_ker_of_rank D C hr] at hg
    exact hg
  have hFK' (k : (S).maximalCompact) (x : harishChandraSpace S F₀.toFrechet) :
      eF (κF k x) = D.coefficientRepresentation ρ k.val.val (eF x) := by
    rw [hFK, D.coefficientKRepresentation_apply]
    exact congrArg (fun g : G => D.coefficientRepresentation ρ g (eF x)) (heK k)
  have hTraceF (g : (R).zeroGroup) :
      LinearMap.trace ℂ F₀.Space (F₀.action g).toLinearMap =
        LinearMap.trace ℂ ξ (D.coefficientRepresentation ρ g.val) := by
    have hconj : e₀.conj (F₀.action g).toLinearMap = D.coefficientRepresentation ρ g.val := by
      apply LinearMap.ext
      intro x
      change e₀ (F₀.action g (e₀.symm x)) = D.coefficientRepresentation ρ g.val x
      rw [hact, e₀.apply_symm_apply]
    rw [← hconj, LinearMap.trace_conj']
  obtain ⟨hirrF, hsum⟩ := hChar hirr e eL H heL he had _ κF dF eF
    (fun k => hν k.val) hFK' hFL
  obtain ⟨σK, σ, ηK, hσ, _, hσLie, hη, hσCov, hdualTrace⟩ :=
    hType H _ κF dF hHC_F.2.2 hirrF
  refine ⟨χ, hχ, fun μ hμ => ⟨harrisKottwitzStableClassMeasures D C μ hμ, ?_⟩⟩
  let μS := harrisNormOneMeasure D C μ
  have hμS : IsHaarMeasure μS := hRep.1 μ hμ
  obtain ⟨g₁, hs₁, hc₁, _, _, htrace₁, hz₁, hell₁⟩ :=
    hIndex hconn htop hzero H _ σK σ hσ μS hμS Set.univ Filter.univ_mem
  obtain ⟨g₂, hs₂, hc₂, _, _, htrace₂, hz₂, hell₂⟩ :=
    hEP hconn htop hzero F₀ hfd κF dF hHC_F μS hμS Set.univ Filter.univ_mem
  let f₂ := (n : ℂ)⁻¹ • g₂
  obtain ⟨F₁, hF₁⟩ := hExtend hirr hr χ hχ g₁ hs₁ hc₁
  have hs₂' : ContMDiff 𝓘(ℝ, (S).lieAlgebra) 𝓘(ℝ, ℂ) ∞ f₂ :=
    ((((n : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff).comp hs₂
  obtain ⟨F₂, hF₂⟩ := hExtend hirr hr χ hχ f₂ hs₂'
    (hc₂.mul_left (f := fun _ => (n : ℂ)⁻¹))
  have hscaleOrb (δ : (S).zeroGroup) (m : OrbitalMeasureData μS δ) :
      orbitalIntegralOn m (fun x => f₂ x) =
        (n : ℂ)⁻¹ * orbitalIntegralOn m (fun x => g₂ x) := by
    change (∫ q, TraceFormula.twistedOrbitFunction (MonoidHom.id _) δ
      (fun x : (S).zeroGroup => f₂ x) q ∂m.quotient) =
      (n : ℂ)⁻¹ * ∫ q, TraceFormula.twistedOrbitFunction (MonoidHom.id _) δ
        (fun x : (S).zeroGroup => g₂ x) q ∂m.quotient
    rw [← integral_const_mul]
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | _ x => simp only [TraceFormula.twistedOrbitFunction_mk, f₂, Pi.smul_apply, smul_eq_mul]
  refine ⟨F₁, F₂, ?_, ?_, ?_⟩
  · refine harrisNormOneStableTestValues D C ρ hOrb hLimit hr hμ hχ F₁ g₁ hF₁ hz₁
      (fun k => LinearMap.det (1 - H.minusAd k)) (fun k => LinearMap.trace ℂ _ (σK k⁻¹))
      ?_ ?_
    · intro k hk m
      exact hell₁ ⟨k.val, (S).maximalCompact_le_zeroGroup k.property⟩ k rfl hk m
    · intro γ d k hd hk _
      simpa only [hdualTrace] using hsum ηK hη d k hd hk
  · refine harrisNormOneStableTestValues D C ρ hOrb hLimit hr hμ hχ F₂ f₂ hF₂
      (fun δ hreg hn m => by rw [hscaleOrb, hz₂ δ hreg hn m, mul_zero])
      (fun _ => 1) (fun k => LinearMap.trace ℂ ξ (D.coefficientRepresentation ρ k.val.val) / n)
      ?_ ?_
    · intro k hk m
      let δ : (S).zeroGroup := ⟨k.val, (S).maximalCompact_le_zeroGroup k.property⟩
      have h := hell₂ δ hk m
      rw [mul_one, hscaleOrb, mul_left_comm, h]
      change (n : ℂ)⁻¹ * LinearMap.trace ℂ F₀.Space (F₀.action k.val).toLinearMap = _
      rw [hTraceF k.val, div_eq_mul_inv, mul_comm]
    · intro γ d k _ hk hstable
      simpa only [div_one] using And.intro (fun _ : Fin n => one_ne_zero (α := ℂ))
        (harrisNormOneEulerPoincareTraceSum D C ρ hr hχ γ d k hk hstable)
  · intro P hP
    obtain ⟨hTrace, hRestricted⟩ := hRep.2 P
    obtain ⟨hadm, hfinite, κP, dP, hHC_P, hlength⟩ := hRestricted χ⁻¹ hP
    let V := harrisNormOneHilbertRepresentation D C P
    obtain ⟨eP, _, hPK, hPL⟩ := hModule P hfinite κP dP hHC_P
    obtain ⟨_, hEP_eq⟩ := hCohomology P χ hirr hχ hP eK eL heKLie heAd κP dP κF dF
      eP eF hPK hPL hFK hFL
    have hI := (hTrace μ g₁ F₁.toFun _ hF₁).mp (htrace₁ V hadm κP dP hHC_P hlength)
    have hE := (hTrace μ f₂ F₂.toFun _ hF₂).mp
      (hasTraceOn_smul (htrace₂ V hadm κP dP hHC_P hlength) (n : ℂ)⁻¹)
    rw [← hEP_eq, mul_comm, ← div_eq_mul_inv] at hE
    refine ⟨?_, fun _ => ⟨_, hI⟩, finiteDimensional_relativeCohomology D C ρ P, hE⟩
    intro hoff
    obtain ⟨z, cF, cπ, hne, hcF, hcπ⟩ :=
      harrisNormOneIndexCentralScalars D C ρ hirr hχ P hP hoff eL dP dF eP eF hPL hFL
    have hAdi : IsAdmissibleGKModule κP := finiteDimensional_gkIntertwiners S V.toFrechet hadm hHC_P.1
    have hIdx := harrisNormOneDolbeaultIndex_eq_zero D C hX3 hconn H κP dP dF hHC_P.2.2 hAdi
      σK σ hσ hσLie hσCov z cF cπ hne hcF hcπ
    have hEPoff := harrisEulerPoincare_eq_zero_of_offCharacter D C ρ hirr hχ P hP hoff
    exact ⟨by simpa only [hIdx, Int.cast_zero] using hI,
      by simpa only [hEPoff, zero_div] using hE⟩

end Langlands.Shimura.KottwitzReal
