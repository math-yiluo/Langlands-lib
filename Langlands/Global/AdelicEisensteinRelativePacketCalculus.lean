import Langlands.Global.AdelicEisensteinRelativeParameterRestriction
import Langlands.Global.AdelicUniformGrowthPacketCalculus
import Langlands.Global.AdelicEisensteinDerivativeTemperedness
import Langlands.Global.AdelicEisensteinUnitaryGrowthProof
import Langlands.Global.AdelicEisensteinUnitaryExponentProof
import Langlands.Global.AdelicNormOneSiegelDerivativeInterpolation
import Langlands.Global.AdelicWavePacketNormOnePairingIntegrability

/-! # Relative imaginary Eisenstein packets in the original spectral coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff Distributions NNReal ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions
  AdelicSiegelFactors Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "A" => AdelicGroupPoints F G
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "Ev" => finitePlotSmoothEvaluation F G
local notation "Z₀" => RestrictionSplitCentre.canonicalSubgroup F G

/-- Projecting the imaginary parameter to its relative part gives a smooth packet map
in the original Lebesgue coordinates. All enveloping derivatives pass under the integral.
The map gives the original packet on the norm-one group, where the packet decay
estimate implies rapid decay of every derivative word. -/
def EisensteinRelativePacketCalculusStatement : Prop :=
  ∀ (fam : StandardParabolicFamily F G) {K : Subgroup A} (hK : IsIwasawaCompact (fam.p fam.bot) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → 0 < N → IsClosedSubgroup rho →
    ∀ (J : StandardIndex F G fam.i fam.ν) (hKJ : IsIwasawaCompact (fam.p J) K)
      (r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J))
      [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
      [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
      (hA : IsSplitTorus (fam.A J).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
      (φ : A → ℂ),
    IsSquareIntegrableInducedForm K hKJ.isCompact rho hsmooth hcalc (fam.p J) (fam.iU J) (fam.l J) φ →
    ∀ (E : ComplexCharacterParameter F (fam.P J) → A → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P J))),
    Set.range (imaginaryParameter F (fam.P J)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKJ.eisensteinSeries φ lam) →
    ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P J)),
    let X := Fin n → ℝ
    let B := 𝓓((⊤ : Opens X), ℂ)
    let proj := eisensteinRelativeParameterProjection r fam.connectedReductive
    let act := adelicEnvelopingAction F G hsmooth hcalc
    ∃ (f : X → S) (packet : B →ₗ[ℂ] S),
      (∀ x, Ev (f x) = E (imaginaryParameter F (fam.P J) (proj (e x)))) ∧
      (∀ b u g, Integrable (fun x => b x * Ev (act u (f x)) g) ∧
        Ev (act u (packet b)) g = ∫ x, b x * Ev (act u (f x)) g) ∧
      (∀ b, IsLeftInvariantUnder F G Z₀ (Ev (packet b))) ∧
      (∀ b, EqOn (Ev (packet b)) (fun g => ∫ x, b x * E (imaginaryParameter F (fam.P J) (e x)) g)
        (normOneSubgroup F G : Set A)) ∧
      (WavePacketSiegelDecayStatement → ∀ b (w : List (smoothModel F d)),
        HasNormOneSiegelRapidDecay rho (adelicIteratedDirectionalValue hsmooth w (Ev (packet b))))

set_option maxHeartbeats 6700000 in
theorem eisensteinRelativePacketCalculus : EisensteinRelativePacketCalculusStatement (F := F) (G := G) := by
  intro fam K hK N d rho hsmooth hcalc hmax hN hrho J hKJ r _ _ _ hA hT φ hφ E D hD hE hreg n e
    X B proj act
  let hG := fam.connectedReductive
  let yCoord : X →ₗ[ℝ] X := e.symm.toLinearMap.comp (proj.comp e.toLinearMap)
  have hCoord (x : X) : e (yCoord x) = proj (e x) := e.apply_symm_apply _
  have hCont : Continuous yCoord := yCoord.continuous_of_finiteDimensional
  let hGrow := eisensteinUnitaryUniformGrowth F G (fam.P J) (fam.M J) (fam.U J) (fam.A J)
    (fam.p J) (fam.iU J) (fam.l J) (fam.a J) r hA hT hG (fam.isUnipotentRadical J)
    K hKJ rho hsmooth hcalc φ hmax hrho hφ E D hD hE hreg n e
  obtain ⟨f₀, hf₀, hf₀C, hBounds⟩ :=
    eisensteinDerivativeTemperedness eisensteinUnitaryUniformGrowth eisensteinUnitaryExponent
      F G (fam.P J) (fam.M J) (fam.U J) (fam.A J) (fam.p J) (fam.iU J) (fam.l J) (fam.a J)
      r hA hT hG (fam.isUnipotentRadical J) K hKJ rho hsmooth hcalc φ hmax hN hrho hφ E D hD hE hreg e
  let f (x : X) := f₀ (yCoord x)
  have hf (x : X) : Ev (f x) = E (imaginaryParameter F (fam.P J) (proj (e x))) := by
    change evaluate F G (f₀ (yCoord x)).val = _
    rw [hf₀, hCoord]
  have hLift (b : B) :
      ∃ Ψ : S, ∀ u g, Integrable (fun x => b x * Ev (act u (f x)) g) ∧
        Ev (act u Ψ) g = ∫ x, b x * Ev (act u (f x)) g := by
    let C₀ := yCoord '' tsupport b
    have hC₀ : IsCompact C₀ := b.hasCompactSupport.image hCont
    obtain ⟨L, R, f₁, hL, hf₁, hFam⟩ := hGrow C₀ hC₀
    have hC (x : X) (hx : x ∈ Function.support b) : yCoord x ∈ C₀ :=
      mem_image_of_mem _ (subset_tsupport _ hx)
    have hMatch (x : X) (hx : x ∈ Function.support b) : f x = f₁ (yCoord x) :=
      finitePlotSmoothEvaluation_injective F G ((hf₀ _).trans (hf₁ _ (hC x hx)).symm)
    have hGrowth : IsUniformGrowthFamily rho hsmooth hcalc L R f (Function.support b) := by
      refine ⟨fun x hx => ?_, fun u => ?_⟩
      · rw [hMatch x hx]
        exact hFam.1 _ (hC x hx)
      · obtain ⟨M, hM⟩ := hFam.2 u
        exact ⟨M, fun x hx g => by rw [hMatch x hx]; exact hM _ (hC x hx) g⟩
    obtain ⟨Ψ, _, hΨ⟩ := uniformGrowthPacketCalculus rho hsmooth hcalc hN volume b
      (b.contDiff.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
      f L R hL hGrowth (fun g => (b.contDiff.continuous.mul ((hf₀C g).comp hCont)).aestronglyMeasurable)
    exact ⟨Ψ, hΨ⟩
  choose packetValue hDiff using hLift
  have hVal (b : B) (g : A) : Ev (packetValue b) g = ∫ x, b x * Ev (f x) g := by
    simpa only [map_one, Module.End.one_apply] using (hDiff b 1 g).2
  have hIntegrable (b : B) (g : A) : Integrable (fun x => b x * Ev (f x) g) := by
    simpa only [map_one, Module.End.one_apply] using (hDiff b 1 g).1
  let packet : B →ₗ[ℂ] S :=
    { toFun := packetValue
      map_add' a b := by
        apply finitePlotSmoothEvaluation_injective F G
        funext g
        change Ev (packetValue (a + b)) g = Ev (packetValue a + packetValue b) g
        simp only [map_add, Pi.add_apply, hVal]
        change (∫ x, (a x + b x) * Ev (f x) g) = _
        simp only [add_mul]
        exact integral_add (hIntegrable a g) (hIntegrable b g)
      map_smul' c b := by
        apply finitePlotSmoothEvaluation_injective F G
        funext g
        change Ev (packetValue (c • b)) g = Ev (c • packetValue b) g
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, hVal]
        change (∫ x, (c * b x) * Ev (f x) g) = _
        simp only [mul_assoc, integral_const_mul] }
  have hCov (x : X) := eisensteinRelativeParameterRestriction r hA hT hKJ hG φ hφ.2.1
    E D hD hE hreg (e x)
  have hPacketInv (b : B) : IsLeftInvariantUnder F G Z₀ (Ev (packet b)) := by
    intro z hz g
    change Ev (packetValue b) (z * g) = Ev (packetValue b) g
    simp only [hVal, hf]
    exact integral_congr_ae (ae_of_all _ fun x => congrArg (b x * ·) ((hCov x).1 z hz g))
  have hPacketOn (b : B) (g : A) (hg : g ∈ normOneSubgroup F G) :
      Ev (packet b) g = ∫ x, b x * E (imaginaryParameter F (fam.P J) (e x)) g := by
    change g ∈ (normOneSubgroup F G : Set A) at hg
    change Ev (packetValue b) g = _
    simp only [hVal, hf]
    exact integral_congr_ae (ae_of_all _ fun x => congrArg (b x * ·) ((hCov x).2 hg))
  refine ⟨f, packet, hf, hDiff, hPacketInv, hPacketOn, fun hDecay b w => ?_⟩
  let Θ (g : A) := ∫ x, b x * E (imaginaryParameter F (fam.P J) (e x)) g
  have hSingle : fam.IsSingleFormWavePacket K rho hsmooth hcalc Θ := by
    let s : ℝ := (2 * Real.pi) ^ n
    have hs : 0 < s := pow_pos (mul_pos two_pos Real.pi_pos) _
    let coeff (x : X) := (s : ℂ) * b x
    refine ⟨J, inferInstance, hKJ, r, inferInstance, inferInstance, inferInstance, hA, hT,
      φ, n, e, coeff, E, D, hφ, contDiff_const.mul b.contDiff, b.hasCompactSupport.mul_left,
      hD, hE, hreg, ?_⟩
    funext g
    symm
    rw [spectralMeasure, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), inv_pow, Complex.real_smul]
    change (↑s⁻¹ : ℂ) * (∫ x, (↑s * b x) * E (imaginaryParameter F (fam.P J) (e x)) g) = _
    simp_rw [mul_assoc, integral_const_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_mul]
  have hPacketRapid : HasNormOneSiegelRapidDecay rho (Ev (packet b)) := by
    let P₀ := Standard.parabolicScheme fam.i fam.ν ∅
    let p₀ := Standard.parabolicHom fam.i fam.ν ∅
    obtain ⟨_, _, hSetup⟩ := exists_siegelAlgebraicSetup_of_generic
      F fam.i fam.ν hG fam.maximalSplit fam.generic
    have hMin : IsMinimalParabolicSubgroup p₀ := hSetup.2.2.1
    let : IsClosedImmersion p₀.hom.hom.left := hMin.isParabolicSubgroup.isClosedSubgroup
    let : IsAffine P₀.X.left := isAffine_of_isAffineHom p₀.hom.hom.left
    obtain ⟨_, _, hDecayBound⟩ := hDecay F G hG K rho hsmooth hcalc hmax hrho
      ⟨P₀, inferInstance, p₀, inferInstance, hMin, fam.isIwasawaCompact_standardBot hK⟩
      Θ hSingle.isWavePacket
    intro T i nu T₀ j hsetup C t Ω hΩ m
    obtain ⟨M, hM⟩ := hDecayBound T i nu T₀ j hsetup C t Ω hΩ m
    refine ⟨max M 0, le_max_right _ _, fun a g hg hg₁ => ?_⟩
    rw [hPacketOn b g hg₁]
    change ‖Θ g‖ * adelicLogHeight F G rho g ^ m ≤ _
    have h := (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (one_le_adelicLogHeight rho g)) _)).mp (hM a g hg)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hPacketSmooth : IsAdelicSmoothFunction F G (Ev (packet b)) := by
    let Ψ := packet b
    refine ⟨Ψ.val.property, fun g => (finitePlotSmoothSlice F G g Ψ).property, ?_⟩
    obtain ⟨L, hL⟩ := Ψ.property.2
    refine ⟨L.toSubgroup, L.isOpen, fun l hl g => ?_⟩
    exact congrArg (fun v : ContinuousRationalFunctions F G => evaluate F G v g) (hL ⟨l, hl⟩)
  apply normOneSiegelDerivativeInterpolation rho hsmooth hG hrho _ hPacketSmooth (hPacketInv b) hPacketRapid _ w
  intro v
  let C₀ := yCoord '' tsupport b
  have hC₀ : IsCompact C₀ := b.hasCompactSupport.image hCont
  obtain ⟨k, hk⟩ := hBounds C₀ hC₀
  refine ⟨k, fun T i nu T₀ j hsetup t Ω hΩ => ?_⟩
  obtain ⟨M, _, hM⟩ := hk v T i nu T₀ j hsetup t Ω hΩ
  let B₀ := ∫ x, ‖b x‖
  refine ⟨B₀ * M, fun _ a ha gR hgR => ?_⟩
  let g := positiveMap F G T i T₀ j a * gR
  let u := adelicDirectionalWordEnveloping hsmooth v
  let bound := M * Real.sqrt (siegelModulus F G T i nu T₀ j a) * adelicLogHeight F G rho g ^ k
  have hEvalWord (h : S) :
      Ev (act u h) g = adelicIteratedDirectionalValue hsmooth v (Ev h) g := by
    exact congrFun (evaluate_adelicDirectionalWordEnveloping hsmooth hcalc v h) g
  have hDom (x : X) :
      ‖b x * Ev (act u (f x)) g‖ ≤ ‖b x‖ * bound := by
    by_cases hx : b x = 0
    · simp [hx]
    · have hxc : yCoord x ∈ C₀ := mem_image_of_mem _ (subset_tsupport _ hx)
      rw [norm_mul, hEvalWord]
      have h := hM (yCoord x) hxc 1 (Subgroup.one_mem Z₀) a ha gR hgR
      simp only [one_mul] at h
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  change ‖adelicIteratedDirectionalValue hsmooth v (Ev (packetValue b)) g‖ ≤
    B₀ * M * Real.sqrt (siegelModulus F G T i nu T₀ j a) * adelicLogHeight F G rho g ^ k
  rw [← hEvalWord (packetValue b), (hDiff b u g).2]
  calc
    _ ≤ ∫ x, ‖b x * Ev (act u (f x)) g‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖b x‖ * bound :=
      integral_mono (hDiff b u g).1.norm
        ((b.contDiff.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).norm.mul_const _)
        hDom
    _ = _ := by rw [integral_mul_const]; unfold bound B₀; ring

end Langlands.Global
