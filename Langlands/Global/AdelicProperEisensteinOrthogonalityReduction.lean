import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Global.AdelicEisensteinAmbientShiftProof
import Langlands.Global.AdelicEisensteinRegularParameterProof
import Langlands.Global.AdelicProperEisensteinOrthogonality
import Langlands.Global.AdelicProperEisensteinRelativeOrthogonality
import Langlands.Global.AdelicSymmetricFamilyDensity
import Langlands.Global.AdelicTopPairingTransport

/-! # Reduction of proper Eisenstein orthogonality to pairing estimates -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints
  Automorphic.GroupSchemeFunctions AdelicSiegelFactors RestrictionSplitCentre
  Langlands.Analysis.Meromorphic

/-- The norm-one pairing estimates used in the proper-parabolic orthogonality argument.
The test is a square-integrable form for the full parabolic. The required family has
integrable paired enveloping translates and continuous scalar pairing in relative
imaginary coordinates. -/
def ProperEisensteinPairingRegularityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (P : StandardIndex F G fam.i fam.ν),
    P ≠ fam.top →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p fam.bot) K)
      (hKP : IsIwasawaCompact (fam.p P) K),
    IsMaximalCompactSubgroup F G K →
    IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ ψ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ →
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p fam.top) (fam.iU fam.top) (fam.l fam.top) ψ →
    ∀ [IsClosedImmersion (fam.p P).hom.hom.left]
      (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
      [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
      [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
      (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
      (E : ComplexCharacterParameter F (fam.P P) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P P))),
    Set.range (imaginaryParameter F (fam.P P)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
    ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (fam.p P)),
      ∃ (f : (Fin n → ℝ) → FinitePlotSmoothRationalFunctions F G)
        (g : FinitePlotSmoothRationalFunctions F G),
        evaluate F G g.val = ψ ∧
        (∀ x, evaluate F G (f x).val = E (imaginaryParameter F (fam.P P) (e x).val)) ∧
        let p := normOnePairingSlice (1 : AdelicGroupPoints F G)
        let act := adelicEnvelopingAction F G hsmooth hcalc
        let nu := normOneRationalQuotientHaarMeasure F G
        (∀ x u v, Integrable (fun q => p (act u (f x)) q * star (p (act v g) q)) nu) ∧
        Continuous (fun x => ∫ q, p (f x) q * star (p g q) ∂nu)

/-- The full proper-parabolic orthogonality statement follows from finite centre
transfer, Fréchet continuation and the indicated norm-one pairing estimates. -/
def ProperEisensteinOrthogonalityReductionStatement : Prop :=
  ParabolicLeviCenterRestrictionStatement.{0} →
    EisensteinMeromorphicContinuationStatement.{0} →
      ProperEisensteinPairingRegularityStatement →
        ProperEisensteinOrthogonalityStatement

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 70000 in
theorem properEisensteinOrthogonalityReduction : ProperEisensteinOrthogonalityReductionStatement := by
  classical
  intro hCenter hMero hReg F _ _ G _ _ _ fam P hP K hK hKP hmax hGood
    N d rho hsmooth hcalc hrho φ hφ _ r _ _ _ hA hT E D hD hE hreg x ψ hψ z hz
  let hG := fam.connectedReductive
  obtain ⟨N', rho', hN', hrho', hchange⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup rho hrho hsmooth hcalc
  have hφ' : IsSquareIntegrableInducedForm K hK.isCompact rho' hsmooth hcalc
      (fam.p P) (fam.iU P) (fam.l P) φ :=
    ⟨(hchange _ _ _).mp hφ.1, hφ.2⟩
  have hψ' : IsSquareIntegrableInducedForm K hK.isCompact rho' hsmooth hcalc
      (fam.p fam.top) (fam.iU fam.top) (fam.l fam.top) ψ :=
    ⟨(hchange _ _ _).mp hψ.1, hψ.2⟩
  obtain ⟨_, hψcent⟩ := fam.topInducingInvariance
    (fam.isIwasawaCompact_index hK fam.top) hψ
  let : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P P)) := (hE 1).1
  let : FiniteDimensional ℝ (ComplexCharacterParameter F (fam.P P)) :=
    FiniteDimensional.trans ℝ ℂ _
  let : FiniteDimensional ℝ (RealCharacterParameter F (fam.P P)) :=
    FiniteDimensional.of_injective (imaginaryParameter F _) (imaginaryParameter_injective _)
  let Rel := relativeParameterSpace (F := F) (fam.p P)
  let n := Module.finrank ℝ Rel
  let eRel : (Fin n → ℝ) ≃ₗ[ℝ] Rel := (Module.finBasis ℝ Rel).equivFun.symm
  obtain ⟨f, g, hg, hf, hint, hc⟩ := hReg F G fam P hP K hK hKP hmax hGood rho' hN' hrho'
    hsmooth hcalc φ ψ hφ' hψ' r hA hT E D hD hE hreg eRel
  have hgcent : ∀ a ∈ canonicalSubgroup F G, ∀ y,
      evaluate F G g.val (y * a) = evaluate F G g.val y := by
    rw [hg]
    intro a ha y
    rw [Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G ha) y]
    exact hψcent a ha y
  have hgfin : IsAdelicCenterFinite F G hsmooth hcalc g := by
    apply (isCenterFiniteFunction_evaluate_iff F G hsmooth hcalc g).mp
    rw [hg]
    exact hψ.1.2.2.2.1
  have hzero := properEisensteinRelativeOrthogonality hCenter hMero F G fam P hP r hA hT
    K hKP hmax rho' hN' hrho' hsmooth hcalc φ hφ' E D hD hE hreg eRel f g hf hgcent hgfin hint hc
  let split := relativeAmbientParameterEquiv r hG
  let xRel := (split.symm x).1
  let v := (split.symm x).2
  let x₀ := eRel.symm xRel
  let lam := imaginaryParameter F (fam.P P) x
  let lamRel := imaginaryParameter F (fam.P P) xRel.val
  let ambient := imaginaryParameter F G v
  have hparam : lam = lamRel + parameterRestrict (fam.p P) ambient := by
    change imaginaryParameter F (fam.P P) x = _
    rw [← show split (xRel, v) = x from split.apply_symm_apply x]
    exact imaginaryParameter_relativeAmbientParameterEquiv r hG xRel v
  have hphase (y : AdelicGroupPoints F G) : E lam y = parameterPower F G ambient y * E lamRel y := by
    rw [hparam]
    exact eisensteinContinuationAmbientShift_of_regularParameter eisensteinRegularParameter
      F G (fam.P P) (fam.M P) (fam.A P) (fam.p P) (fam.l P) (fam.a P) r hA hT hG K hKP φ y
      (fun lam => E lam y) D (hE y)
      (hreg.imp fun R hR lam _ hregLam => congrFun (hR lam hregLam) y)
      ambient (parameterRealPart_imaginaryParameter _)
      lamRel (hD ⟨xRel.val, rfl⟩) (by rw [← hparam]; exact hD ⟨x, rfl⟩)
  obtain ⟨m, ⟨ec⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
  let s := ec.symm lam
  have hs : ec s = lam := ec.apply_symm_apply _
  have hsD : ec s ∈ D := hs.symm ▸ hD ⟨x, rfl⟩
  obtain ⟨V, -, hsV, R, L, -, u, -, hu⟩ :=
    exists_local_weaklyHolomorphic_eisensteinContinuation r hA hT hKP hMero hG
      (fam.isUnipotentRadical P) rho' hN' hrho' hsmooth hcalc hmax hφ'.1 hE hreg ec hsD
  let fFull : FinitePlotSmoothRationalFunctions F G :=
    (u s : uniformGrowthLevelSubmodule F G rho' hsmooth hcalc R L).val
  have hfFull : evaluate F G fFull.val = E lam := (hu s hsV).trans (congrArg E hs)
  have hfRel : evaluate F G (f x₀).val = E lamRel := by
    rw [hf x₀, show eRel x₀ = xRel from eRel.apply_symm_apply _]
  let p := normOnePairingSlice (1 : AdelicGroupPoints F G)
  let nu := normOneRationalQuotientHaarMeasure F G
  let b (q : NormOneRationalQuotient F G) := p (f x₀) q * star (p g q)
  have hb : Integrable b nu := by
    simpa only [b, p, nu, map_one, Module.End.one_apply] using hint x₀ 1 1
  have hbzero : (∫ q, b q ∂nu) = 0 := hzero x₀
  have hsame (q : NormOneRationalQuotient F G) : p fFull q = p (f x₀) q := by
    obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective (rationalNormOneSubgroup F G) q
    change normOnePairingSlice (1 : AdelicGroupPoints F G) fFull _ =
      normOnePairingSlice (1 : AdelicGroupPoints F G) (f x₀) _
    rw [normOnePairingSlice_mk, normOnePairingSlice_mk, mul_one, hfFull, hfRel, hphase]
    rw [parameterPower, (characterLog_eq_zero_iff F G _).mpr y.property, map_zero,
      Complex.exp_zero, one_mul]
  have hconj : (fun q => p g q * star (p fFull q)) = fun q => star (b q) := by
    funext q
    rw [hsame q]
    simp only [b, star_mul, star_star]
  have hbFull : Integrable (fun q => p g q * star (p fFull q)) nu := by
    rw [hconj]
    change Integrable (fun q => starRingEnd ℂ (b q)) nu
    exact hb.mono (Complex.continuous_conj.comp_aestronglyMeasurable hb.aestronglyMeasurable)
      (ae_of_all _ fun q => by rw [Complex.norm_conj])
  have hbFull0 : (∫ q, p g q * star (p fFull q) ∂nu) = 0 := by
    rw [hconj]
    change (∫ q, starRingEnd ℂ (b q) ∂nu) = 0
    rw [integral_conj, hbzero, map_zero]
  let a := map F (fam.P fam.top) G (fam.p fam.top) z
  have ha : a ∈ canonicalSubgroup F G := fam.topPositive_mem_canonical hz
  have hshift (y : AdelicGroupPoints F G) :
      evaluate F G fFull.val (a * y) = parameterPower F G ambient a * evaluate F G fFull.val y := by
    have hRel : E lamRel (a * y) = E lamRel y := by
      rw [← Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G ha) y]
      exact eisensteinContinuation_relative_splitCentreInvariant r hA hT hG hKP hφ.2.1
        hE hreg xRel.property (hD ⟨xRel.val, rfl⟩) a ha y
    have hchar : parameterPower F G ambient (a * y) =
        parameterPower F G ambient a * parameterPower F G ambient y := by
      rw [← parameterCharacter_apply, ← parameterCharacter_apply, ← parameterCharacter_apply,
        map_mul, Units.val_mul]
    rw [hfFull, hphase (a * y), hphase y, hRel, hchar, mul_assoc]
  obtain ⟨t, -, hPair⟩ := fam.topPairingTransport K hK.isCompact
  have hPair' := hPair g fFull z (parameterPower F G ambient a)
    (by rw [hg]; exact hψcent a ha) hshift hbFull
  simp only [hg, hfFull] at hPair'
  refine ⟨hPair'.1, hPair'.2.trans ?_⟩
  change star (parameterPower F G ambient a) * _ *
    (∫ q, p g q * star (p fFull q) ∂nu) = 0
  rw [hbFull0, mul_zero]

end Langlands.Global
