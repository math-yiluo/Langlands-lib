import Langlands.Automorphic.GroupSchemeInvariantFormsComparison
import Langlands.Global.AdelicTopPairingTransport
import Langlands.Global.AdelicStandardTopAutomorphy
import Langlands.Global.AdelicTruncationCentralCovariance

/-! # The weak pairing expansion for the full source with proper weak terms zero -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "A" => AdelicGroupPoints F G
local notation "QG" => NormOneRationalQuotient F G
local notation "dg" => normOneRationalQuotientHaarMeasure F G
local notation "P" => fam.P fam.top
local notation "H" => fam.isIwasawaCompact_index hK fam.top
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom

local instance : IsIso (fam.p fam.top) := fam.isIso_topParabolic
attribute [local instance] isClosedImmersion_p

omit [NumberField F] in
private theorem isEmpty_top_relativeSimpleRoots : IsEmpty (fam.relativeSimpleRoots fam.top : Type) := by
  classical
  exact ⟨fun a => (Finset.mem_filter.mp a.property).2
    ((ArthurTruncation.mem_simpleFinset _ _).mp (Finset.mem_filter.mp a.property).1)⟩

/-- The characteristic integrand at the unit shift is independent of the full-source
parameter because an ambient character power is trivial on norm-one points. -/
theorem topParameterTwist_truncatedPairingIntegrand_one (lam : ComplexCharacterParameter F P)
    (φ Φ : A → ℂ) :
    fam.truncatedPairingIntegrand 1 ((H).parameterTwist φ lam) Φ =
      fam.truncatedPairingIntegrand 1 φ Φ := by
  funext q
  have h1 : fam.centralPoint 1 = (1 : A) := by simp [centralPoint]
  let m : normOneSubgroup F G := q.out
  have hPow : (H).heightPower lam m.val = 1 := by
    rw [IsIwasawaCompact.heightPower_eq_parameterPower_of_isIso]
    exact InducedInnerProductIntegrable.parameterPower_of_characterLog_eq_zero _
      ((characterLog_eq_zero_iff F G _).mpr m.property)
  change (H).parameterTwist φ lam (m.val * fam.centralPoint 1) * star (Φ (m.val * fam.centralPoint 1)) =
    φ (m.val * fam.centralPoint 1) * star (Φ (m.val * fam.centralPoint 1))
  rw [h1, mul_one, IsIwasawaCompact.parameterTwist, hPow, mul_one]

/-- If the proper weak terms of the full-source twist vanish, its weak pairing expansion
has only the full-group summand. With the inverse quotient Haar scalar as the full-group
weight, the regularized pairing is the actual untruncated norm-one integral. -/
def TopSourceWeakPairingExpansionStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (φ Φ : A → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p fam.top) (fam.iU fam.top)
      (fam.l fam.top) φ →
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    Integrable (fam.truncatedPairingIntegrand 1 φ Φ) dg →
    ∀ lam : ComplexCharacterParameter F P,
      let E := (H).parameterTwist φ lam
      fam.IsWeakConstantTerm hsmooth Kinf rho fam.top E E →
      (∀ Q : Idx, Q ≠ fam.top → fam.IsWeakConstantTerm hsmooth Kinf rho Q E 0) →
      (∀ Q : Idx, Q ≠ fam.top → ∃ ΦQ, fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ ΦQ) →
      ∃ data : ∀ Q : Idx, fam.UnitaryPairingExpansion Q,
        fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 E Φ data ∧
        (data fam.top).exponents = {0} ∧
        (∀ Q : Idx, Q ≠ fam.top → data Q = UnitaryPairingExpansion.zero fam Q) ∧
        ∀ (vol : Idx → ℝ), vol fam.top = c⁻¹ → ∀ T : V fam.T,
          fam.regularizedPairing vol data T = ∫ q : QG, fam.truncatedPairingIntegrand 1 φ Φ q ∂dg

set_option maxHeartbeats 4100000 in
theorem topSourceWeakPairingExpansion : fam.TopSourceWeakPairingExpansionStatement hK := by
  classical
  let : IsEmpty (fam.relativeSimpleRoots fam.top : Type) := fam.isEmpty_top_relativeSimpleRoots
  obtain ⟨c, hC, hPair⟩ := fam.topPairingTransport K hK.isCompact
  refine ⟨c, by exact_mod_cast hC, ?_⟩
  intro N d rho hsmooth hcalc φ Φ hφ hΦ hInt lam E hTop hProper hTest
  let I := ∫ q : QG, fam.truncatedPairingIntegrand 1 φ Φ q ∂dg
  let B := (c : ℂ) * I
  have hAut := (fam.isAutomorphicOn_top_iff rho hsmooth hcalc Kinf E).mp hTop.isAutomorphicOn
  let f := ofRationalSmoothFunction F G E hAut.1 hAut.2.1
  let g := ofRationalSmoothFunction F G Φ hΦ.1.1 hΦ.1.2.1
  let p := normOnePairingSlice (1 : A)
  have hEval : (fun q => p f q * star (p g q)) = fam.truncatedPairingIntegrand 1 φ Φ := by
    rw [← fam.topParameterTwist_truncatedPairingIntegrand_one hK lam φ Φ]
    funext q
    let m : normOneSubgroup F G := q.out
    conv_lhs => rw [← show LeftCosetSpace.mk (rationalNormOneSubgroup F G) m = q from Quotient.out_eq q]
    rw [normOnePairingSlice_mk, normOnePairingSlice_mk, mul_one]
    unfold truncatedPairingIntegrand centralTranslate
    rw [show fam.centralPoint 1 = (1 : A) by simp [centralPoint], mul_one]
    rfl
  let topData : fam.UnitaryPairingExpansion fam.top :=
    ⟨{0}, fun _ => MvPolynomial.C B, by intro u hu; rw [Finset.mem_singleton.mp hu, map_zero]⟩
  let data (Q : Idx) : fam.UnitaryPairingExpansion Q :=
    if h : Q = fam.top then h.symm ▸ topData else UnitaryPairingExpansion.zero fam Q
  have hDataTop : data fam.top = topData := dite_eq_left rfl
  have hDataProper {Q : Idx} (hQ : Q ≠ fam.top) : data Q = UnitaryPairingExpansion.zero fam Q := dite_eq_right hQ
  have hUnshift (v : A → ℂ) : fam.centralTranslate 1 v = v := by
    funext y
    simp [centralTranslate, centralPoint]
  have hIntZero (Q : Idx) (x : AdelicGroupPoints F (fam.P Q)) (u : A → ℂ) :
      Integrable (fam.squareIntegrablePairingIntegrand K Q x u 0)
        (fam.squareIntegrablePairingMeasure K hK.isCompact Q) ∧
        (∫ w, fam.squareIntegrablePairingIntegrand K Q x u 0 w
          ∂fam.squareIntegrablePairingMeasure K hK.isCompact Q) = 0 := by
    have h : fam.squareIntegrablePairingIntegrand K Q x u 0 = 0 := by
      funext q
      simp [squareIntegrablePairingIntegrand]
    rw [h]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  refine ⟨data, ?_, by simp [hDataTop, topData], fun _ => hDataProper, ?_⟩
  · intro Q
    by_cases hQ : Q = fam.top
    · subst Q
      refine ⟨E, Φ, {lam}, fun _ => φ, hTop, fam.isWeakConstantTerm_top hΦ, ?_, ?_⟩
      · refine ⟨fun _ _ => hφ, ?_⟩
        rw [Finset.sum_singleton, show (H).parameterTwist φ lam = E from rfl, sub_self]
        intro u hu x hx
        exact hIntZero fam.top x u
      · intro x hx b hb
        have hx0 : characterLog F P x = 0 := hb.trans (Finset.sum_of_isEmpty _)
        have hxC := fam.topPositive_mem_canonical hx
        have hEshift (y : A) : E (map F P G (fam.p fam.top) x * y) = E y := by
          have hp1 : (H).heightPower lam (map F P G (fam.p fam.top) x) = 1 := by
            rw [IsIwasawaCompact.heightPower, (H).height_map, hx0, map_zero, Complex.exp_zero]
          obtain ⟨_, hcent⟩ := fam.topInducingInvariance H hφ
          simp only [E, IsIwasawaCompact.parameterTwist, (H).heightPower_mul_of_isIso, hcent _ hxC, hp1, one_mul]
        have hΦshift (y : A) : Φ (map F P G (fam.p fam.top) x * y) = Φ y := by
          obtain ⟨ν, hν⟩ := hΦ.2.1
          rw [hν _ hxC, InducedInnerProductIntegrable.parameterPower_of_characterLog_eq_zero]
          · exact one_mul _
          · rw [characterLog_map, hx0, map_zero]
        obtain ⟨hI, hPairEq⟩ := hPair f g x 1 hEshift (fun y => by
          change Φ (map F P G (fam.p fam.top) x * y) = 1 * Φ y
          rw [one_mul]
          exact hΦshift y) (hEval.symm ▸ hInt)
        constructor
        · intro u hu
          rw [Finset.mem_singleton.mp hu]
          simp only [hUnshift]
          exact hI
        · simp only [Finset.sum_singleton, hUnshift, hDataTop]
          simp only [normalizedPairing, halfModulus, fam.halfModulusParameter_top_eq_zero,
            InducedInnerProductIntegrable.parameterPower_zero, one_pow, inv_one, one_mul]
          change (∫ w, fam.squareIntegrablePairingIntegrand K fam.top x
              (evaluate F G f.val) (evaluate F G g.val) w
              ∂fam.squareIntegrablePairingMeasure K hK.isCompact fam.top) = topData.eval b
          rw [hPairEq, hEval, star_one, one_mul]
          simp [topData, UnitaryPairingExpansion.eval, B, I]
    · obtain ⟨ΦQ, hΦQ⟩ := hTest Q hQ
      refine ⟨0, ΦQ, ∅, fun _ => 0, hProper Q hQ, hΦQ, ?_, ?_⟩
      · refine ⟨fun v hv => (Finset.notMem_empty v hv).elim, ?_⟩
        rw [Finset.sum_empty, sub_zero]
        intro u hu x hx
        exact hIntZero Q x u
      · rw [hDataProper hQ]
        exact fam.isNormalizedPairingExpansion_empty K hK.isCompact Q _ _
  · intro vol hVol T
    have hzero (Q : Idx) (hQ : Q ≠ fam.top) : (data Q).regularizedConeIntegral T = 0 := by
      rw [hDataProper hQ]
      simp [UnitaryPairingExpansion.regularizedConeIntegral, UnitaryPairingExpansion.zero]
    have hCone : topData.regularizedConeIntegral T = B := by
      simp only [topData, UnitaryPairingExpansion.regularizedConeIntegral, Finset.sum_singleton,
        Finset.sum_of_isEmpty, Complex.exp_zero, one_mul, polynomialShift, MvPolynomial.aeval_C]
      by_cases hB : B = 0
      · simp [negativeOrthantRegularizedIntegral, hB]
      · rw [negativeOrthantRegularizedIntegral, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.support_C,
          ite_eq_right hB, Finset.sum_singleton, MvPolynomial.coeff_C, ite_eq_left rfl,
          Finset.prod_of_isEmpty, mul_one]
    rw [regularizedPairing, finsum_eq_single _ fam.top (fun Q hQ => by rw [hzero Q hQ, mul_zero]),
      hDataTop, hCone, hVol, Complex.ofReal_inv]
    have hcℂ : (c : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    change (c : ℂ)⁻¹ * ((c : ℂ) * I) = I
    rw [← mul_assoc, inv_mul_cancel₀ hcℂ, one_mul]

end Langlands.Global.StandardParabolicFamily
