import Langlands.Global.AdelicNormOneEnvelopingAdjoint
import Langlands.Global.AdelicEisensteinDerivativeTemperedness
import Langlands.Global.AdelicNormOneSiegelDerivativeDecay
import Langlands.Global.AdelicNormOneSiegelPairing
import Langlands.Global.AdelicProperEisensteinOrthogonalityReduction
import Langlands.Global.AdelicSiegelPointTorusFactor

/-! # Norm-one pairing regularity for proper Eisenstein orthogonality -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Set
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints AdelicSiegelFactors
  InfiniteAdelicGroupPoints RestrictionSplitCentre PositiveRealTorus Langlands.Geometry.Manifold
  Langlands.Algebra.SignedCartanCasimir

section Pairing

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "nu" => normOneRationalQuotientHaarMeasure F G
local notation "slice" => normOnePairingSlice (1 : A)

set_option maxHeartbeats 2200000 in
private theorem normOneSiegelPairing_of_tempered_and_rapid {X : Type} [MetricSpace X] [ProperSpace X]
    (hG : IsConnectedReductive G) {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hrho : IsClosedSubgroup rho) (f : X → S) (g : S)
    (hf : ∀ y, Continuous (fun x => evaluate F G (f x).val y))
    (hg : HasNormOneSiegelRapidDecay rho (evaluate F G g.val))
    (hTempered : ∀ (C₀ : Set X), IsCompact C₀ →
      ∃ k : ℕ, ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
        (ν : cocharacterLattice T) (T₀ : CommGroupScheme (Spec (CommRingCat.of F)))
        (j : T₀ ⟶ T), IsSiegelAlgebraicSetup F G T i ν T₀ j →
      ∀ (t : ℝ≥0ˣ) (Ω : Set A), IsCompact Ω →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ C₀, ∀ a ∈ weakSimpleRootChamber F T₀ T j G i ν t, ∀ wR ∈ Ω,
          let y := positiveMap F G T i T₀ j a * wR
          ‖evaluate F G (f x).val y‖ ≤
            B * Real.sqrt (siegelModulus F G T i ν T₀ j a) * adelicLogHeight F G rho y ^ k) :
    (∀ x, Integrable (fun q => slice (f x) q * star (slice g q)) nu) ∧
    Continuous (fun x => ∫ q, slice (f x) q * star (slice g q) ∂nu) := by
  apply normOneSiegelPairing hG rho hrho f g hf
  intro C₀ hC₀ T i ν T₀ j hSetup C t Ω hΩ d
  obtain ⟨W, hW, hFact⟩ := exists_isCompact_siegelPoint_eq_mul hG hSetup rho hrho C t hΩ
  obtain ⟨k, hB⟩ := hTempered C₀ hC₀
  obtain ⟨B, hB0, hGrow⟩ := hB T i ν T₀ j hSetup t W hW
  obtain ⟨L, hL, hDec⟩ := hg T i ν T₀ j hSetup C t Ω hΩ (k + d)
  refine ⟨B * L, mul_nonneg hB0 hL, fun x hx a y hSiegel hyOne => ?_⟩
  obtain ⟨wR, hwR, hy⟩ := hFact a y hSiegel hyOne
  have ha : a ∈ weakSimpleRootChamber F T₀ T j G i ν t := by
    obtain ⟨_, _, _, _, _, _, ha, _⟩ := hSiegel
    exact ha
  let σ := adelicLogHeight F G rho y
  let δ := siegelModulus F G T i ν T₀ j a
  have hσ : 0 < σ := zero_lt_one.trans_le (one_le_adelicLogHeight rho y)
  have hδ : 0 ≤ δ := by
    unfold δ siegelModulus
    exact finprod_nonneg fun _ => finprod_nonneg fun _ => pow_nonneg (NNReal.coe_nonneg _) _
  have hE : ‖evaluate F G (f x).val y‖ ≤ B * Real.sqrt δ * σ ^ k := by
    simpa only [σ, δ, hy] using hGrow x hx a ha wR hwR
  have hTest := hDec a y hSiegel hyOne
  change ‖evaluate F G g.val y‖ * σ ^ (k + d) ≤ L * Real.sqrt δ at hTest
  rw [norm_mul, show ‖star (evaluate F G g.val y)‖ = ‖evaluate F G g.val y‖ from Complex.norm_conj _]
  change ‖evaluate F G (f x).val y‖ * ‖evaluate F G g.val y‖ ≤ B * L * (δ / σ ^ d)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hσ _)).mpr
  calc _ ≤ (B * Real.sqrt δ * σ ^ k * ‖evaluate F G g.val y‖) * σ ^ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
          (pow_nonneg hσ.le _)
    _ = (B * Real.sqrt δ) * (‖evaluate F G g.val y‖ * σ ^ (k + d)) := by rw [pow_add]; ring
    _ ≤ (B * Real.sqrt δ) * (L * Real.sqrt δ) :=
      mul_le_mul_of_nonneg_left hTest (mul_nonneg hB0 (Real.sqrt_nonneg _))
    _ = B * L * δ := by rw [show (B * Real.sqrt δ) * (L * Real.sqrt δ) =
        B * L * (Real.sqrt δ) ^ 2 by ring, Real.sq_sqrt hδ]

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "UEA" => AdelicEnvelopingAlgebra F G hsmooth
local notation "W" => smoothModel F d

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem directionalWord_append (w v : List W) :
    adelicDirectionalWordEnveloping hsmooth (w ++ v) =
      adelicDirectionalWordEnveloping hsmooth w * adelicDirectionalWordEnveloping hsmooth v := by
  let := fun p : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F p
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, W) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  induction w with
  | nil => simp [adelicDirectionalWordEnveloping]
  | cons X w ih =>
    have heq (D : List W) : adelicDirectionalWordEnveloping hsmooth (X :: D) =
        realGenerator (L := GroupLieAlgebra 𝓘(ℝ, W) (InfiniteAdelicGroupPoints F G)) X *
          adelicDirectionalWordEnveloping hsmooth D := rfl
    simp only [List.cons_append, heq, ih, mul_assoc]

omit [IsAffineHom G.X.hom] in
private theorem integrable_envelopingPairing_of_words
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (f g : S)
    (h : ∀ w v : List W,
      Integrable (fun q =>
        slice (adelicEnvelopingAction F G hsmooth hcalc (adelicDirectionalWordEnveloping hsmooth w) f) q *
          star (slice (adelicEnvelopingAction F G hsmooth hcalc (adelicDirectionalWordEnveloping hsmooth v) g) q)) nu) :
    ∀ u v : UEA, Integrable (fun q =>
      slice (adelicEnvelopingAction F G hsmooth hcalc u f) q *
        star (slice (adelicEnvelopingAction F G hsmooth hcalc v g) q)) nu := by
  intro u v
  have hu : u ∈ Submodule.span ℂ (Set.range (adelicDirectionalWordEnveloping hsmooth)) :=
    span_adelicDirectionalWordEnveloping hsmooth ▸ Submodule.mem_top
  have hv : v ∈ Submodule.span ℂ (Set.range (adelicDirectionalWordEnveloping hsmooth)) :=
    span_adelicDirectionalWordEnveloping hsmooth ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨s, rfl⟩ := hv; exact h w s
    | zero => simp [map_zero, mul_zero]
    | add a b _ _ ha hb =>
      convert ha.add hb using 1
      funext q
      simp only [map_add, LinearMap.add_apply, Pi.add_apply, star_add, mul_add]
    | smul c a _ ha =>
      convert ha.const_mul (star c) using 1
      funext q
      simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, star_mul]
      ring
  | zero => simp [map_zero, zero_mul]
  | add a b _ _ ha hb =>
    convert ha.add hb using 1
    funext q
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul]
  | smul c a _ ha =>
    convert ha.const_mul c using 1
    funext q
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

end Pairing

/-- The rapidly decreasing order-zero bound needed from full-group square-integrability. -/
def TopSquareIntegrableNormOneSiegelDecayStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p fam.bot) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → 0 < N → IsClosedSubgroup rho →
    ∀ ψ : AdelicGroupPoints F G → ℂ,
      IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
        (fam.p fam.top) (fam.iU fam.top) (fam.l fam.top) ψ → HasNormOneSiegelRapidDecay rho ψ

/-- The tested norm-one pairing requirements follow from the spectral exponent estimate,
Fréchet continuation and order-zero rapid decay for the full-group square-integrable test. -/
def ProperEisensteinPairingRegularityReductionStatement : Prop :=
  EisensteinMeromorphicContinuationStatement.{0} → EisensteinUnitaryExponentStatement →
    TopSquareIntegrableNormOneSiegelDecayStatement → ProperEisensteinPairingRegularityStatement

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem properEisensteinPairingRegularityReduction : ProperEisensteinPairingRegularityReductionStatement := by
  classical
  intro hMero hExp hTest F _ _ G _ _ _ fam P _ K hK hKP hmax _ N d rho hN hrho hsmooth hcalc
    φ ψ hφ hψ _ r _ _ _ hA hT E D hD hE hreg n e
  let hG := fam.connectedReductive
  let : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P P)) := (hE 1).1
  let : FiniteDimensional ℝ (ComplexCharacterParameter F (fam.P P)) := FiniteDimensional.trans ℝ ℂ _
  let : FiniteDimensional ℝ (RealCharacterParameter F (fam.P P)) :=
    FiniteDimensional.of_injective (imaginaryParameter F _) (imaginaryParameter_injective _)
  let m := Module.finrank ℝ (RealCharacterParameter F (fam.P P))
  let eFull : (Fin m → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P) :=
    (Module.finBasis ℝ (RealCharacterParameter F (fam.P P))).equivFun.symm
  let eRel : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    eFull.symm.toLinearMap ∘ₗ (relativeParameterSpace (F := F) (fam.p P)).subtype ∘ₗ e.toLinearMap
  have hRel (x : Fin n → ℝ) : eFull (eRel x) = (e x).val := eFull.apply_symm_apply _
  have hRelC : Continuous eRel := eRel.continuous_of_finiteDimensional
  obtain ⟨f, hf, hfC, hBound⟩ := eisensteinDerivativeTemperedness (eisensteinUnitaryUniformGrowthReduction hMero)
    hExp F G (fam.P P) (fam.M P) (fam.U P) (fam.A P) (fam.p P) (fam.iU P) (fam.l P)
    (fam.a P) r hA hT hG (fam.isUnipotentRadical P) K hKP rho hsmooth hcalc φ hmax hN hrho hφ
    E D hD hE hreg eFull
  obtain ⟨hψrat, hψcent⟩ := fam.topInducingInvariance (fam.isIwasawaCompact_index hK fam.top) hψ
  let g := ofRationalSmoothFunction F G ψ hψrat hψ.1.2.1
  have hg : evaluate F G g.val = ψ := rfl
  have hdec := hTest F G fam K hK rho hsmooth hcalc hmax hN hrho ψ hψ
  have hdecWords := normOneSiegelDerivativeDecay hG K rho hsmooth hcalc hmax hrho ψ
    ⟨hψrat, hψ.1.2⟩ hψcent hdec
  let fRel (x : Fin n → ℝ) := f (eRel x)
  refine ⟨fRel, g, hg, fun x => ?_, ?_, ?_⟩
  · change evaluate F G (f (eRel x)).val = _
    rw [hf, hRel]
  · intro x
    apply integrable_envelopingPairing_of_words hsmooth hcalc
    intro w v
    let f₀ (_ : ℝ) := adelicEnvelopingAction F G hsmooth hcalc
      (adelicDirectionalWordEnveloping hsmooth w) (fRel x)
    let g₀ := adelicEnvelopingAction F G hsmooth hcalc (adelicDirectionalWordEnveloping hsmooth v) g
    have hg₀ : HasNormOneSiegelRapidDecay rho (evaluate F G g₀.val) := by
      dsimp only [g₀]
      rw [evaluate_adelicDirectionalWordEnveloping, hg]
      exact hdecWords v
    refine (normOneSiegelPairing_of_tempered_and_rapid hG rho hrho f₀ g₀
      (fun y => by
        change Continuous (fun _ : ℝ => evaluate F G (f₀ 0).val y)
        exact continuous_const) hg₀ (fun _ _ => ?_)).1 0
    obtain ⟨k, hk⟩ := hBound {eRel x} isCompact_singleton
    refine ⟨k, fun T i ν T₀ j hsetup t Ω hΩ => ?_⟩
    obtain ⟨B, hB0, hB⟩ := hk w T i ν T₀ j hsetup t Ω hΩ
    refine ⟨B, hB0, fun _ _ a ha wR hwR => ?_⟩
    have h := hB (eRel x) (mem_singleton _) 1 (Subgroup.one_mem _) a ha wR hwR
    dsimp only [f₀]
    rw [evaluate_adelicDirectionalWordEnveloping]
    simpa only [one_mul] using h
  · apply (normOneSiegelPairing_of_tempered_and_rapid hG rho hrho fRel g
      (fun y => (hfC y).comp hRelC) (hg.symm ▸ hdec) (fun C hC => ?_)).2
    obtain ⟨k, hk⟩ := hBound (eRel '' C) (hC.image hRelC)
    refine ⟨k, fun T i ν T₀ j hsetup t Ω hΩ => ?_⟩
    obtain ⟨B, hB0, hB⟩ := hk [] T i ν T₀ j hsetup t Ω hΩ
    exact ⟨B, hB0, fun x hx a ha wR hwR => by
      simpa only [one_mul, adelicIteratedDirectionalValue_nil] using
        hB (eRel x) (mem_image_of_mem _ hx) 1 (Subgroup.one_mem _) a ha wR hwR⟩

end Langlands.Global
