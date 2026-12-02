import Langlands.Global.AdelicCharacteristicSpectralTestLimit
import Langlands.Global.AdelicCoordinatePolynomialFourier
import Langlands.Global.AdelicSingleFormRelativeWavePacketTest
import Langlands.Global.AdelicWavePacketConvolutionReduction
import Langlands.Global.AdelicWavePacketRationalInvariance

/-! # Vanishing of tested regularized pairings for relative Eisenstein packets -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Topology

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors
  Automorphic.GroupSchemeFunctions ImaginaryAxis Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "A" => AdelicGroupPoints F G
local notation "Y" => NormOneRationalQuotient F G

section Coordinates

variable (J : StandardIndex F G fam.i fam.ν) {σ : Type*} [Fintype σ]
  (relative : (σ → ℝ) ≃ₗ[ℝ] ↥(relativeParameterSpace (F := F) (fam.p J)))

private theorem measurePreserving_packetReindex (i : σ ≃ Fin (Fintype.card σ)) :
    MeasurePreserving (LinearEquiv.funCongrLeft ℝ ℝ i)
      (spectralMeasure (Fintype.card σ)) (coordinateSpectralMeasure σ) := by
  have h : MeasurePreserving (LinearEquiv.funCongrLeft ℝ ℝ i) volume volume := by
    convert volume_measurePreserving_piCongrLeft (fun _ : σ => ℝ) i.symm using 1
    funext x j
    obtain ⟨z, rfl⟩ := i.symm.surjective j
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    change x (i (i.symm z)) = x z
    rw [i.apply_symm_apply]
  refine ⟨h.measurable, ?_⟩
  rw [coordinateSpectralMeasure, spectralMeasure, Measure.map_smul _ h.measurable.aemeasurable,
    h.map_eq]

include hK in
private theorem relativeWavePacketSingleFormTest_reindexed
    (hDecay : WavePacketRapidDecayStatement) (hmax : IsMaximalCompactSubgroup F G K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hrho : IsClosedSubgroup rho) {Φ φ : A → ℂ}
    (hΦ : IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ)
    (horth : ∀ Ψ, fam.IsSingleFormWavePacket K rho hsmooth hcalc Ψ →
      ∫ q : RationalQuotient F G, Φ q.out * starRingEnd ℂ (Ψ q.out)
        ∂(rationalQuotientHaarMeasure F G) = 0)
    [IsClosedImmersion (fam.p J).hom.hom.left] (hKJ : IsIwasawaCompact (fam.p J) K)
    (r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A J).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (hφ : IsSquareIntegrableInducedForm K hKJ.isCompact rho hsmooth hcalc (fam.p J) (fam.iU J) (fam.l J) φ)
    {E : ComplexCharacterParameter F (fam.P J) → A → ℂ} {D : Set (ComplexCharacterParameter F (fam.P J))}
    (hD : range (imaginaryParameter F (fam.P J)) ⊆ D)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hreg : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKJ.eisensteinSeries φ lam)
    {f : (σ → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) :
    let pairing (q : Y) :=
      (∫ x, f x * E (imaginaryParameter F (fam.P J) (relative x).val)
        (q.out : normOneSubgroup F G).val ∂(coordinateSpectralMeasure σ)) *
        starRingEnd ℂ (Φ (q.out : normOneSubgroup F G).val)
    Integrable pairing (normOneRationalQuotientHaarMeasure F G) ∧
      ∫ q, pairing q ∂(normOneRationalQuotientHaarMeasure F G) = 0 := by
  let i := Fintype.equivFin σ
  let e := LinearEquiv.funCongrLeft ℝ ℝ i
  let c := e.toContinuousLinearEquiv
  have hm : MeasurePreserving c (spectralMeasure (Fintype.card σ)) (coordinateSpectralMeasure σ) :=
    measurePreserving_packetReindex i
  have hf' : ContDiff ℝ ∞ (f ∘ e) := hf.comp c.contDiff
  have hs : HasCompactSupport (f ∘ e) :=
    hfs.comp_isClosedEmbedding c.toHomeomorph.isClosedEmbedding
  have h := relativeWavePacketSingleFormTest hDecay F G fam K hK rho hsmooth hcalc hmax hrho
    Φ hΦ horth J inferInstance hKJ r inferInstance inferInstance inferInstance hA hT φ
    (e.trans relative) (f ∘ e) E D hφ hf' hs hD hE hreg
  intro pairing
  have heq (g : A) :
      (∫ z, (f ∘ e) z * E (imaginaryParameter F (fam.P J) ((e.trans relative) z).val) g
          ∂(spectralMeasure (Fintype.card σ))) =
        ∫ x, f x * E (imaginaryParameter F (fam.P J) (relative x).val) g
          ∂(coordinateSpectralMeasure σ) :=
    hm.integral_comp c.toHomeomorph.measurableEmbedding
      (fun x => f x * E (imaginaryParameter F (fam.P J) (relative x).val) g)
  simpa only [heq, pairing] using h

end Coordinates

variable (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T) (J : StandardIndex F G fam.i fam.ν)
  [IsClosedImmersion (fam.p J).hom.hom.left] (hKJ : IsIwasawaCompact (fam.p J) K)
  (r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A J).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {n m j : ℕ} (full : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P J))
  (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ))
  (eZ : RealCharacterDual F (fam.P fam.top) ≃ₗ[ℝ] (Fin j → ℝ))
  {σ : Type*} [Fintype σ] (relative : (σ → ℝ) ≃ₗ[ℝ] ↥(relativeParameterSpace (F := F) (fam.p J)))

/-- Orthogonality to the single-form packets forces the regularized tests on the relative
imaginary axis to tend to zero along a strictly dominant nonzero coroot ray. The input
is the exponential comparison at the identity central translate. -/
def RelativeRegularizedPacketLimitStatement : Prop :=
  have := ‹IsClosedImmersion (fam.p J).hom.hom.left›;
  EisensteinMeromorphicContinuationStatement.{0} → WavePacketRapidDecayStatement →
  C.compactSubgroup = K → ArthurTruncation.IsRationalCovering C →
  (∀ y : Y, ∃ T, y ∈ fam.truncationRegion hK C T₀ T) →
  IsMaximalCompactSubgroup F G K →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)),
    0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
      (Φ φ : A → ℂ),
      IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
      (∀ Ψ, fam.IsSingleFormWavePacket K rho hsmooth hcalc Ψ →
        ∫ q : RationalQuotient F G, Φ q.out * starRingEnd ℂ (Ψ q.out)
          ∂(rationalQuotientHaarMeasure F G) = 0) →
      IsSquareIntegrableInducedForm K hKJ.isCompact rho hsmooth hcalc (fam.p J) (fam.iU J) (fam.l J) φ →
    ∀ (E : ComplexCharacterParameter F (fam.P J) → A → ℂ) (D : Set (ComplexCharacterParameter F (fam.P J))),
      range (imaginaryParameter F (fam.P J)) ⊆ D →
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
      (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKJ.eisensteinSeries φ lam) →
    ∀ (R : ℝ) (representative : V fam.T → (Fin n → ℂ) → ℂ) (domain : V fam.T → Set (Fin n → ℂ)),
      (∀ T, fam.IsRegularTruncationParameter R T →
        IsOpen (domain T) ∧ range imaginarySlice ⊆ domain T ∧ DifferentiableOn ℂ (representative T) (domain T)) →
      (∀ δ : ℝ, 0 < δ → ∀ Λ : Set (Fin n → ℝ), Bornology.IsBounded Λ →
        ∃ (B ε : ℝ) (k : ℕ), 0 < B ∧ 0 < ε ∧
          ∀ T, fam.IsRegularTruncationParameter R T →
          (∀ α ∈ simpleRelativeRoots fam.i fam.ν, δ * ‖eT T‖ ≤ eval fam.T α T) →
          ∀ x ∈ Λ,
            ‖fam.truncatedPairing hK C T₀ T 1 (E (imaginaryParameter F (fam.P J) (full x))) Φ -
              representative T (imaginarySlice x)‖ ≤ B * Real.exp (-ε * ‖eT T‖) *
              (1 + ‖eZ (characterLog F (fam.P fam.top) (1 : fam.positiveSplitComponent fam.top).val)‖ ^ k)) →
    ∀ (v : V fam.T), v ≠ 0 → v ∈ fam.coroots.realCorootSpan →
      (∀ α ∈ simpleRelativeRoots fam.i fam.ν, 0 < eval fam.T α v) →
      ∀ f : (σ → ℝ) → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
        let test (k : ℕ) (x : σ → ℝ) :=
          f x * representative ((k : ℝ) • v) (imaginarySlice (full.symm (relative x).val))
        (∀ᶠ k : ℕ in atTop, Integrable (test k) (coordinateSpectralMeasure σ)) ∧
          Tendsto (fun k => ∫ x, test k x ∂(coordinateSpectralMeasure σ)) atTop (𝓝 0)

theorem relativeRegularizedPacketLimit :
    fam.RelativeRegularizedPacketLimitStatement hK C T₀ J hKJ r hA hT full eT eZ relative := by
  intro hMero hDecay hC hCov hTotal hmax N d rho hN hrho hsmooth hcalc Φ φ hΦ horth hφ
    E D hD hE hreg R representative domain hAnalytic hEstimate v hv hspan hpos f hf hfs
  let u : (σ → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    full.symm.toLinearMap.comp ((relativeParameterSpace (F := F) (fam.p J)).subtype.comp relative.toLinearMap)
  let : IsAffine (fam.P J).X.left := isAffine_of_isAffineHom (fam.p J).hom.hom.left
  let E' (x : Fin n → ℝ) := E (imaginaryParameter F (fam.P J) (full x))
  have hCont : Continuous fun z : (Fin n → ℝ) × A => E' z.1 z.2 :=
    continuous_eisensteinContinuation_imaginary r hA hT hKJ hMero fam.connectedReductive
      (fam.isUnipotentRadical J) rho hN hrho hsmooth hcalc hmax hφ.1 hE hreg hD full
  have hInv (x : Fin n → ℝ) (a : A) (ha : a ∈ rationalSubgroup F G) (g : A) :
      E' x (a * g) = E' x g :=
    eisensteinContinuation_leftRationalInvariant hKJ hφ.1.1 (fam.isUnipotentRadical J) r hA hT
      fam.connectedReductive hE hreg (hD ⟨full x, rfl⟩) a ha g
  have hω (T : V fam.T) (hregT : fam.IsRegularTruncationParameter R T) :
      Continuous fun x => representative T (imaginarySlice x) := by
    obtain ⟨ho, ha, hd⟩ := hAnalytic T hregT
    rw [continuous_iff_continuousAt]
    intro x
    exact (hd.continuousOn.continuousAt (ho.mem_nhds (ha ⟨x, rfl⟩))).comp
      continuous_imaginarySlice.continuousAt
  have hEst (δ : ℝ) (hδ : 0 < δ) (Λ : Set (Fin n → ℝ)) (hΛ : Bornology.IsBounded Λ) :
      ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ T, fam.IsRegularTruncationParameter R T →
        (∀ α ∈ simpleRelativeRoots fam.i fam.ν, δ * ‖eT T‖ ≤ eval fam.T α T) →
        ∀ x ∈ Λ, ‖fam.truncatedPairing hK C T₀ T 1 (E' x) Φ - representative T (imaginarySlice x)‖ ≤
          B * Real.exp (-ε * ‖eT T‖) := by
    obtain ⟨B, ε, k, hB, hε, hbound⟩ := hEstimate δ hδ Λ hΛ
    refine ⟨2 * B, ε, by positivity, hε, fun T hregT hδT x hx => ?_⟩
    have hb := hbound T hregT hδT x hx
    simp only [OneMemClass.coe_one, characterLog_one, map_zero, norm_zero] at hb
    calc
      _ ≤ B * Real.exp (-ε * ‖eT T‖) * (1 + (0 : ℝ) ^ k) := hb
      _ ≤ B * Real.exp (-ε * ‖eT T‖) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [zero_pow_le_one (M₀ := ℝ) k]) (by positivity)
      _ = _ := by ring
  have hpkt := fam.relativeWavePacketSingleFormTest_reindexed hK J relative hDecay hmax rho hsmooth hcalc
    hrho hΦ horth hKJ r hA hT hφ hD hE hreg hf hfs
  have hAxis (x : σ → ℝ) : E' (u x) = E (imaginaryParameter F (fam.P J) (relative x).val) := by
    simp only [E', u, LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  have hμ : IsFiniteMeasureOnCompacts (coordinateSpectralMeasure σ) := by
    unfold coordinateSpectralMeasure
    apply IsFiniteMeasureOnCompacts.smul
    exact ENNReal.pow_ne_top (by simp [Real.pi_pos])
  let : SFinite (coordinateSpectralMeasure σ) := by
    unfold coordinateSpectralMeasure
    infer_instance
  have hLimit := fam.characteristicSpectralTestLimit hK C T₀ (coordinateSpectralMeasure σ) u eT
    hC hCov hTotal u.continuous_of_finiteDimensional R v hv hspan hpos E' Φ representative hCont hInv hΦ.1.2.1.1
    hΦ.1.1 hω hEst f hf.continuous hfs (by simpa only [hAxis] using hpkt.1)
  simp only [hAxis, hpkt.2] at hLimit
  simpa only [u, LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] using hLimit

end Langlands.Global.StandardParabolicFamily
