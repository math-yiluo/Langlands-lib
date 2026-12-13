import Langlands.Representation.RealReductive.CartanTubeNeighborhoodProof
import Langlands.Representation.RealReductive.ComplexGroupLefschetzComparisonProof
import Langlands.Representation.RealReductive.ComplexLefschetzDensityDeterminantProof
import Langlands.Representation.RealReductive.ComplexLefschetzDensityLimitProof
import Langlands.Representation.RealReductive.ComplexLefschetzOrbitalProfileProof
import Langlands.Representation.RealReductive.ComplexLefschetzScalarFunctionStatement
import Langlands.Representation.RealReductive.EulerPoincareCasimirCommutatorProof
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.IndexRepresentation
import Langlands.Representation.RealReductive.LefschetzCasimirVanishingProof
import Langlands.Representation.RealReductive.LefschetzDensityKFiniteProof
import Langlands.Representation.RealReductive.LefschetzDensityTraceComparisonProof

/-! # The common trace and orbital test for a scalar Casimir -/

noncomputable section

namespace Langlands.RealReductive

open Filter MeasureTheory Set Langlands.LinearLieGroup Langlands.Shimura
open Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open scoped ContDiff Manifold _root_.Topology

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace
  RealReductiveGroup.maximalCompactMeasurableSpace RealReductiveGroup.maximalCompactBorelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe w w₂

set_option maxHeartbeats 850000 in
theorem complexLefschetzScalarFunction (n : ℕ)
    [MeasurableSpace (⊤ : Subgroup (ComplexGroup n))]
    [BorelSpace (⊤ : Subgroup (ComplexGroup n))] :
    ComplexLefschetzScalarFunctionStatement.{w, w₂} n := by
  intro σ J hJ hσ R hR hdag hComm hCenter hMultiplier τ hτ hτinv D hD hExp E hE
    B hBD N Y s hY hAdapted hΩ F hFd ρF dF hF θF hθF hθF₂ w₀ hScalar hRealized
    μ hμ μG hμG hμMap W hW
  let G := ComplexGroup n
  let A := MatrixAlgebra n
  let K := (compactInvolution n).unitary
  let Ω : R.envelopingCenter := ⟨R.casimir Y s, hΩ⟩
  let h := R.lefschetzDensity F θF (D.baseChange ℂ)
  let : FiniteDimensional ℂ F.Space := hFd
  let : μ.IsHaarMeasure := hμ
  have hτs : R.IsIdOrInvolutionInverse τ := Or.inr ⟨σ, hComm, by
    intro g
    rw [hR, hR, hτ]
    rfl⟩
  have hFτ (g : G) : θF ∘L F.action g = F.action (τ.toMulEquiv g) ∘L θF := by
    rw [hτ]
    exact hθF g
  obtain ⟨a, b, ha, hb, hab⟩ := eulerPoincareCasimirCommutator R
    τ hτs D hExp B hBD Y s hAdapted hΩ F hFd ρF dF hF θF hFτ hθF₂ w₀ hScalar
  obtain ⟨M, _, hM₁, hConv, -, -, -, hCasimir, hTube, hM₄⟩ :=
    hMultiplier τ hτs D hExp B hBD Y s hAdapted hΩ μ hμ
  obtain ⟨α, hRadius, hNormalize, hLimit⟩ := hM₄ w₀
  obtain ⟨χ₀, hχ₀⟩ := hRealized
  have hAt (j : ℕ) : (α j).transform w₀ = 1 := by
    rw [← hχ₀]
    exact hNormalize j χ₀ hχ₀
  obtain ⟨hK, -, -, -⟩ := complexGroupLefschetzComparison.{w} n R hR hdag
  have hW' : W ∈ nhdsSet (R.maximalCompact : Set G) := by rwa [hK]
  obtain ⟨ε, hε, hSmallTube⟩ := cartanTubeNeighborhood R B W hW'
  obtain ⟨j₀, hj₀⟩ := (hRadius.eventually (gt_mem_nhds hε)).exists
  let φ := M (α j₀) a
  have hh : R.IsKFiniteDensity h := (lefschetzDensityKFinite R F θF (D.baseChange ℂ)).1
  have hRegAction (V : HilbertRepresentation.{0, w} G) (hV : IsAdmissibleLC V.action R.maximalCompact)
      (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
      (hχ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R V.toFrechet) χ) :
      ∀ η (T : V.Space →L[ℂ] V.Space), HasIntegratedOperator V.action ⊤ μ (M η a : G → ℂ) T →
        ∀ (x : harishChandraSpace R V.toFrechet) (y : V.Space),
          R.IsDistributionActionValue V.action a.val x.val y → T x.val = η.transform (χ Ω) • y := by
    intro η T hT x y hy
    exact (hM₁ V hV _ _ (isHarishChandraModuleOf_harishChandra R V.toFrechet) χ hχ η).1
      a T hT x y hy
  have hCas (β η : CasimirMultiplier)
      (hη : ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        η.transform (χ Ω) = (χ Ω - w₀) * β.transform (χ Ω)) := (hCasimir β η w₀ hη).1
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.expChartedSpace
  have hTest (η : CasimirMultiplier) := R.mem_smoothTestFunctions.mp (M η a).property.1
  refine ⟨φ, (hTube (α j₀) a).trans (hSmallTube _ ?_), ?_, ?_, ?_⟩
  · rwa [abs_of_nonneg (α j₀).radius_nonneg]
  · intro V hAdm ρ dπ hV χ hχ I T e he hCompact
    have hTrace := lefschetzDensityTraceComparison R V hAdm μ h (φ : G → ℂ)
      hh.1 (hTest _).1.continuous (hTest _).2 I ((α j₀).transform (χ Ω)) e hCompact (by
        intro S hS x y hy
        exact (hM₁ V hAdm ρ dπ hV χ hχ (α j₀)).1 a S hS x y (ha ▸ hy))
    have hValue : (α j₀).transform (χ Ω) * e = e := by
      by_cases hw : χ Ω = w₀
      · rw [hw, hAt, one_mul]
      · have hNot : χ Ω ∉ spectrum ℂ (UniversalEnvelopingAlgebra.lift ℂ dF (R.casimir Y s)) := by
          rw [hScalar, spectrum.notMem_iff, ← map_sub]
          exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hw)).map _
        have hZero := lefschetzCasimirVanishing R Y s hY ρ dπ ρF dF
          hV.2.2.2.2.2 hF.2.2.2.2.2 (χ Ω) (hχ Ω) hNot (D.baseChange ℂ) T e he
        rw [hZero, mul_zero]
    rwa [hValue] at hTrace
  · intro δ hReg hNonell c O
    exact (complexLefschetzOrbitalProfile.{w} n σ J hJ hσ R hK hCenter τ hτ hτinv μ hμ
      Ω w₀ M (fun η x y => hConv η y x) hCas h hh a b ha hb hab hRegAction μG δ hReg c O).2 hNonell B hTube
      (fun r hr => by
        obtain ⟨j, hj⟩ := (hRadius.eventually (gt_mem_nhds hr)).exists
        exact ⟨α j, hj, hAt j⟩) (α j₀) (hAt j₀)
  · let χ (g : G) := LinearMap.trace ℂ F.Space (F.action g ∘L θF).toLinearMap
    have hχCont : Continuous χ := by
      apply continuous_trace_of_coefficient
      intro v ℓ
      exact ℓ.continuous_of_finiteDimensional.comp
        (F.continuous_action.comp (continuous_id.prodMk continuous_const))
    let P : G →* Module.End ℂ F.Space := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp F.action
    let T := θF.toLinearMap
    have hInter (u : G) : P (σ.inverseUnits u) * T = T * P u :=
      (congrArg ContinuousLinearMap.toLinearMap (hθF u)).symm
    have hχInv : ∀ g g', IsTwistedConjugate ⊤ σ.inverseUnits g g' → χ g = χ g' := by
      rintro g _ ⟨u, -, rfl⟩
      change LinearMap.trace ℂ F.Space (P g * T) =
        LinearMap.trace ℂ F.Space (P (u⁻¹ * g * σ.inverseUnits u) * T)
      simp only [map_mul]
      rw [mul_assoc (P u⁻¹ * P g), hInter u, ← mul_assoc, LinearMap.trace_mul_cycle,
        ← mul_assoc (P u) (P u⁻¹) (P g), ← map_mul, mul_inv_cancel, map_one, one_mul]
    have hDet := complexLefschetzDensityDeterminant n σ R hR hdag (D.baseChange ℂ)
      (fun X Z hZ => by rw [LinearMap.baseChange_tmul, show D X = Z from Subtype.ext ((hD X).trans hZ.symm)])
      E hE
    have hχD (k : K) : h k.val = Complex.ofReal (E k⁻¹).det * χ k.val := by
      unfold h RealReductiveGroup.lefschetzDensity χ
      rw [hDet k, mul_comm]
      exact congrArg (fun z : ℂ => Complex.ofReal (E k⁻¹).det * z)
        (LinearMap.trace_mul_comm ℂ T (P k.val))
    have hEqual (j : ℕ) (k : K) (hReg : ClozelRealPlace.IsRegular (σ.twistedNorm k.val))
        (ν : Measure (Langlands.QuotientIntegration.LeftQuotient (twistedCentralizer σ.inverseUnits k.val)))
        (hν : IsFiniteMeasureOnCompacts ν) (hRight : ∀ g : G, MeasurePreserving
          (Langlands.QuotientIntegration.rightTranslate (twistedCentralizer σ.inverseUnits k.val) g) ν ν) :=
      complexLefschetzOrbitalIntegral_eq_of_profile.{w} n σ R hCenter τ hτ hτinv μ hμ
        Ω w₀ M (fun η x y => hConv η y x) hCas h hh a b ha hb hab hRegAction k.val hReg ν hν hRight
        (α j) (α j₀) ((hAt j).trans (hAt j₀).symm)
    let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
    let eh : (⊤ : Subgroup G) ≃ₜ G :=
      ⟨e.toEquiv, continuous_subtype_val, continuous_id.subtype_mk _⟩
    let em := eh.toMeasurableEquiv
    have hWeak (c : G → ℂ) (hc : R.IsExpSmoothComplex c) :
        Tendsto (fun j => ∫ g, (M (α j) a : G → ℂ) g * c g ∂μG) atTop
          (𝓝 (∫ k : R.maximalCompact, h k.val * c k.val ∂R.maximalCompactHaar)) := by
      have hμMap' : μ.map em = μG := hμMap
      have hintegral (j : ℕ) :
          (∫ g, (M (α j) a : G → ℂ) g * c g ∂μG) =
            ∫ g : (⊤ : Subgroup G), (M (α j) a : G → ℂ) g * c g ∂μ := by
        rw [← hμMap', integral_map_equiv em]
        rfl
      simp_rw [hintegral]
      exact hLimit h hh a ha c hc
    exact complexLefschetzDensityLimit n σ J hJ hσ R hR hK μG hμG E hE χ hχCont hχInv h hχD
      φ (hTest _).1.continuous (hTest _).2 (fun j => M (α j) a)
      (fun j => (hTest (α j)).1.continuous) (fun j => (hTest (α j)).2) hEqual hWeak

end Langlands.RealReductive
