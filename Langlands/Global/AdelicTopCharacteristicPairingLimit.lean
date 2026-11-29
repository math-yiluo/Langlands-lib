import Langlands.Global.AdelicCharacteristicSectorExhaustion
import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeReduction
import Langlands.Global.AdelicNormOneSiegelDerivativeDecay
import Langlands.Global.AdelicNormOneSiegelPairing
import Langlands.Global.AdelicSiegelRationalConjugateCountingProof
import Langlands.Global.AdelicTopEisensteinContinuation

/-! # Full-source characteristic pairing and its sector limit -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors
  Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "A" => AdelicGroupPoints F G
local notation "Q" => NormOneRationalQuotient F G
local notation "nu" => normOneRationalQuotientHaarMeasure F G
local notation "H" => fam.isIwasawaCompact_index hK fam.top

/-- The unshifted full-source pairing is integrable if the inducing form has rapid
norm-one Siegel decay and the test is logarithmically square-integrable. -/
def TopCharacteristicPairingIntegrabilityStatement : Prop :=
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  ∀ φ Φ : A → ℂ,
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
        (fam.p fam.top) (fam.iU fam.top) (fam.l fam.top) φ →
    HasNormOneSiegelRapidDecay rho φ →
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    Integrable (fam.truncatedPairingIntegrand 1 φ Φ) nu

set_option maxHeartbeats 2200000 in
/-- Use the order-zero logarithmic growth of the test and absorb it into the arbitrary
logarithmic decay order of the inducing form in the Siegel pairing estimate. -/
theorem topCharacteristicPairingIntegrability :
    fam.TopCharacteristicPairingIntegrabilityStatement hK rho hsmooth hcalc := by
  intro hmax hrho φ Φ hφ hdec hΦ
  obtain ⟨hrat, _⟩ := fam.topInducingInvariance H hφ
  let ψ (_ : ℝ) := ofRationalSmoothFunction F G φ hrat hφ.1.2.1
  let Ψ := ofRationalSmoothFunction F G Φ hΦ.1.1 hΦ.1.2.1
  have hInt := (normOneSiegelPairing fam.connectedReductive rho hrho ψ Ψ
    (fun y => continuous_const) (fun C₀ hC₀ T i ν T₀ j hsetup C t Ω hΩ n => by
      obtain ⟨k, hk⟩ := logSquareIntegrableSiegelDerivativeBounds_of_reduction
        adelicLocalL2DerivativeBound siegelRationalConjugateCounting F G fam.connectedReductive
        K rho hsmooth hcalc hmax hrho fam hK Φ hΦ T i ν T₀ j hsetup C t Ω hΩ
      obtain ⟨B, hB, hBound⟩ := hk []
      obtain ⟨L, hL, hDecay⟩ := hdec T i ν T₀ j hsetup C t Ω hΩ (k + n)
      refine ⟨B * L, mul_nonneg hB hL, fun x hx a y hy hyOne => ?_⟩
      let σ := adelicLogHeight F G rho y
      let δ := siegelModulus F G T i ν T₀ j a
      have hσ : 0 < σ := zero_lt_one.trans_le (one_le_adelicLogHeight rho y)
      have hδ : 0 ≤ δ := by
        unfold δ siegelModulus
        exact finprod_nonneg fun _ => finprod_nonneg fun _ => pow_nonneg (NNReal.coe_nonneg _) _
      have hGrow : ‖Φ y‖ ≤ B * Real.sqrt δ * σ ^ k := by
        simpa only [adelicIteratedDirectionalValue_nil] using hBound a y hy
      have hRapid : ‖φ y‖ * σ ^ (k + n) ≤ L * Real.sqrt δ := hDecay a y hy hyOne
      change ‖φ y * star (Φ y)‖ ≤ B * L * (δ / σ ^ n)
      rw [norm_mul, show ‖star (Φ y)‖ = ‖Φ y‖ from Complex.norm_conj _, mul_comm ‖φ y‖, ← mul_div_assoc]
      apply (le_div_iff₀ (pow_pos hσ _)).mpr
      calc
        _ ≤ (B * Real.sqrt δ * σ ^ k * ‖φ y‖) * σ ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGrow (norm_nonneg _)) (pow_nonneg hσ.le _)
        _ = (B * Real.sqrt δ) * (‖φ y‖ * σ ^ (k + n)) := by rw [pow_add]; ring
        _ ≤ (B * Real.sqrt δ) * (L * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left hRapid (mul_nonneg hB (Real.sqrt_nonneg _))
        _ = B * L * δ := by
          rw [show (B * Real.sqrt δ) * (L * Real.sqrt δ) = B * L * (Real.sqrt δ) ^ 2 by ring,
            Real.sq_sqrt hδ])).1 0
  convert hInt using 1
  funext q
  let m : normOneSubgroup F G := q.out
  have hq : LeftCosetSpace.mk (rationalNormOneSubgroup F G) m = q := Quotient.out_eq q
  conv_rhs => rw [← hq]
  rw [normOnePairingSlice_mk, normOnePairingSlice_mk, mul_one]
  change φ (m.val * fam.centralPoint 1) * star (Φ (m.val * fam.centralPoint 1)) =
    φ m.val * star (Φ m.val)
  rw [show fam.centralPoint 1 = (1 : A) by simp [centralPoint], mul_one]

variable (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T)

/-- For the full source, the norm-one characteristic pairing of the twist equals that
of the untwisted form and tends to the untruncated integral on each strict sector. -/
def TopCharacteristicPairingLimitStatement : Prop :=
  C.compactSubgroup = K → ArthurTruncation.IsRationalCovering C →
  (∀ q : Q, ∃ T, q ∈ fam.truncationRegion hK C T₀ T) →
  ∀ φ Φ : A → ℂ,
    Integrable (fam.truncatedPairingIntegrand 1 φ Φ) nu →
  ∀ (lam : ComplexCharacterParameter F (fam.P fam.top)) {n : ℕ}
    (eT : V fam.T ≃ₗ[ℝ] (Fin n → ℝ)) (δ : ℝ), 0 < δ →
    Tendsto (fun t : Fin n → ℝ =>
      fam.truncatedPairing hK C T₀ (eT.symm t) 1 ((H).parameterTwist φ lam) Φ)
      (comap (fun t : Fin n → ℝ => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ))
      (𝓝 (∫ q, fam.truncatedPairingIntegrand 1 φ Φ q ∂nu))

set_option maxHeartbeats 1300000 in
/-- The multipliers are trivial on the norm-one group, so characteristic exhaustion
identifies the limit even when the complex parameter is outside the imaginary axis. -/
theorem topCharacteristicPairingLimit : fam.TopCharacteristicPairingLimitStatement hK C T₀ := by
  intro hC hcov hcover φ Φ hInt lam n eT δ hδ
  let : IsIso (fam.p fam.top) := fam.isIso_topParabolic
  let : IsClosedImmersion (fam.p fam.top).hom.hom.left := fam.isClosedImmersion_p fam.top
  have hTw : fam.truncatedPairingIntegrand 1 ((H).parameterTwist φ lam) Φ =
      fam.truncatedPairingIntegrand 1 φ Φ := by
    funext q
    let m : normOneSubgroup F G := q.out
    have h1 : fam.centralPoint 1 = (1 : A) := by simp [centralPoint]
    have hPow : (H).heightPower lam m.val = 1 := by
      rw [IsIwasawaCompact.heightPower_eq_parameterPower_of_isIso]
      exact InducedInnerProductIntegrable.parameterPower_of_characterLog_eq_zero _
        ((characterLog_eq_zero_iff F G _).mpr m.property)
    change (H).parameterTwist φ lam (m.val * fam.centralPoint 1) * star (Φ (m.val * fam.centralPoint 1)) =
      φ (m.val * fam.centralPoint 1) * star (Φ (m.val * fam.centralPoint 1))
    rw [h1, mul_one, IsIwasawaCompact.parameterTwist, hPow, mul_one]
  simpa only [truncatedPairing, hTw] using
    fam.characteristicSectorIntegralLimit hK C T₀ hC hcov hcover eT δ hδ _ hInt

end Langlands.Global.StandardParabolicFamily
