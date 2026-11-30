import Langlands.Global.AdelicFullSourceTruncationEstimate
import Langlands.Global.AdelicTruncationHaarWeight

/-! # The positive-rank full-source truncation estimate with the coroot Haar weight

A derived positive-rank full-source estimate. The full-group weight of the full-source
truncation estimate may be taken to be the inverse of the scalar by which the norm-one
quotient of the full Levi subgroup transports to the norm-one quotient of `G`; this is the
full-group value of the coroot Haar weights of `IsTruncationHaarWeight`. The module proves
the full-source estimate for every family of coroot Haar weights, for every compact
satisfying the stated predicates. Delorme fixes a compact in good position with respect to
the minimal Levi subgroup; the proof here covers the broader class through the simple-root
decay of the inducing form and the exhaustion of the norm-one quotient by characteristic
regions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set Metric
open scoped CategoryTheory.MonObj Topology ContDiff ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors
  Automorphic.GroupSchemeFunctions ImaginaryAxis
open InfiniteAdelicGroupPoints (smoothModel)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)

local notation "A" => AdelicGroupPoints F G
local notation "QG" => NormOneRationalQuotient F G
local notation "Qtop" => NormOneRationalQuotient F (fam.M fam.top)
local notation "Γ" => rationalNormOneSubgroup F G
local notation "dg" => normOneRationalQuotientHaarMeasure F G
local notation "dm" => normOneRationalQuotientHaarMeasure F (fam.M fam.top)
local notation "P" => fam.P fam.top
local notation "pG" => fam.p fam.top
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Z" => fam.positiveSplitComponent fam.top

section Transport

variable {K : Subgroup (AdelicGroupPoints F G)}

local notation "S" => FinitePlotSmoothRationalFunctions F G

/-- The transport identity of `TopPairingTransportStatement` for the scalar `t`: for smooth
rationally invariant `f`, `g` on which the image `a` of a full-parabolic point `x` acts by
`1` and `s`, if the norm-one quotient pairing of `f` and `g` is integrable, then the
compact-times-Levi pairing at `x` is integrable and equals `conj s · t` times the norm-one
quotient pairing. -/
def IsTopPairingTransportScalar (hK : IsCompact (K : Set (AdelicGroupPoints F G))) (t : ℝ≥0) :
    Prop :=
  ∀ (f g : FinitePlotSmoothRationalFunctions F G) (x : AdelicGroupPoints F (fam.P fam.top))
    (s : ℂ),
    let a := map F (fam.P fam.top) G (fam.p fam.top) x
    let p := normOnePairingSlice (1 : AdelicGroupPoints F G)
    let b (q : QG) := p f q * star (p g q)
    (∀ y, evaluate F G f.val (a * y) = evaluate F G f.val y) →
    (∀ y, evaluate F G g.val (a * y) = s * evaluate F G g.val y) →
    Integrable b dg →
    let I := fam.squareIntegrablePairingIntegrand K fam.top x
      (evaluate F G f.val) (evaluate F G g.val)
    let measure := fam.squareIntegrablePairingMeasure K hK fam.top
    Integrable I measure ∧
      (∫ z, I z ∂measure) = star s * ((t : ℝ) : ℂ) * (∫ q, b q ∂dg)

set_option maxHeartbeats 2200000 in
/-- A transport scalar exists, and it is the ratio of the total masses of the norm-one
quotients of the full Levi subgroup and of `G`. -/
theorem exists_topPairingTransportScalar_mass (hK : IsCompact (K : Set (AdelicGroupPoints F G))) :
    ∃ t : ℝ≥0, 0 < t ∧ (dm univ).toReal = t * (dg univ).toReal ∧
      fam.IsTopPairingTransportScalar hK t := by
  let ek := compactHaarProbability F G K hK
  let L := fam.l fam.top ≫ fam.p fam.top
  let : IsIso L := fam.isIso_topLevi
  let e := asIso L
  let qIso := normOneQuotientIso e
  obtain ⟨t, ht, hmeasure⟩ := normOneQuotientIsoHaar e
  let kOne (k : K) : normOneSubgroup F G :=
    ⟨k.val, compactSubgroup_le_normOneSubgroup F G K hK k.property⟩
  have hkOne : Continuous kOne := continuous_subtype_val.subtype_mk _
  let translate (k : K) := LeftCosetSpace.rightTranslate Γ (kOne k)
  let project (z : K × Qtop) : QG := translate z.1 (qIso z.2)
  have hproj : Measurable project := by
    let move (z : K × QG) : QG := (MulOpposite.op (kOne z.1)) • z.2
    let lift (z : K × Qtop) : K × QG := (z.1, qIso z.2)
    have hMove : Continuous move :=
      ((MulOpposite.continuous_op.comp hkOne).comp continuous_fst).smul continuous_snd
    have hLift : Measurable lift := measurable_fst.prodMk (qIso.measurable.comp measurable_snd)
    change Measurable (move ∘ lift)
    exact hMove.measurable.comp hLift
  have := normOneHaarRightInvariant F G fam.connectedReductive.smooth fam.connectedReductive.connectedSpace
  have hshift (k : K) : MeasurePreserving (translate k) dg dg :=
    measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G (kOne k)
  have hfibre (k : K) : Measure.map (fun q : Qtop => project (k, q)) dm = (t : ℝ≥0∞) • dg := by
    change Measure.map (translate k ∘ qIso) dm = _
    rw [← Measure.map_map (hshift k).measurable qIso.measurable, hmeasure,
      Measure.map_smul _ (hshift k).measurable.aemeasurable, (hshift k).map_eq]
  have hskew := (MeasurePreserving.id ek).skew_product hproj (Filter.Eventually.of_forall hfibre)
  have hSnd : MeasurePreserving (Prod.snd : K × QG → QG)
      (ek.prod ((t : ℝ≥0∞) • dg)) ((t : ℝ≥0∞) • dg) := measurePreserving_snd
  have hpres : MeasurePreserving project (ek.prod dm) ((t : ℝ≥0∞) • dg) :=
    hSnd.comp hskew
  refine ⟨t, ht, ?_, ?_⟩
  · have h := congrArg (fun m : Measure QG => m univ) hmeasure
    simp only [MeasurableEquiv.map_apply, preimage_univ, Measure.smul_apply, smul_eq_mul] at h
    rw [h, ENNReal.toReal_mul, ENNReal.coe_toReal]
  intro f g x s a p b hf hg hb I measure
  have heq (z : K × Qtop) : I z = star s * b (project z) := by
    have hq : LeftCosetSpace.mk (rationalNormOneSubgroup F (fam.M fam.top)) z.2.out = z.2 :=
      Quotient.out_eq z.2
    have hpt : project z = LeftCosetSpace.mk Γ (normOnePointsIso e z.2.out * kOne z.1) := by
      change LeftCosetSpace.rightTranslate Γ (kOne z.1) (normOneQuotientIso e z.2) = _
      conv_lhs => rw [← hq]
      rw [normOneQuotientIso_mk, LeftCosetSpace.rightTranslate_mk]
    let w : AdelicGroupPoints F G := map F (fam.M fam.top) G L
      (z.2.out : normOneSubgroup F (fam.M fam.top)).val * z.1.val
    have hw : (normOnePointsIso e z.2.out * kOne z.1).val = w := rfl
    have hp (u : S) : p u (project z) = evaluate F G u.val w := by
      rw [hpt]
      change normOnePairingSlice (1 : AdelicGroupPoints F G) u
          (LeftCosetSpace.mk Γ (normOnePointsIso e z.2.out * kOne z.1)) = _
      rw [normOnePairingSlice_mk, mul_one, hw]
    change evaluate F G f.val (a * map F (fam.M fam.top) G L
        (z.2.out : normOneSubgroup F (fam.M fam.top)).val * z.1.val) *
        star (evaluate F G g.val (a * map F (fam.M fam.top) G L
          (z.2.out : normOneSubgroup F (fam.M fam.top)).val * z.1.val)) =
      star s * (p f (project z) * star (p g (project z)))
    simp only [mul_assoc a, ← show w = map F (fam.M fam.top) G L
      (z.2.out : normOneSubgroup F (fam.M fam.top)).val * z.1.val from rfl, hf, hg, hp, star_mul]
    ring
  have hb' : Integrable b ((t : ℝ≥0∞) • dg) := hb.smul_measure_nnreal
  refine ⟨((hpres.integrable_comp_of_integrable hb').const_mul (star s)).congr
    (Filter.Eventually.of_forall (fun z => (heq z).symm)), ?_⟩
  have hbMap : AEStronglyMeasurable b (Measure.map project (ek.prod dm)) :=
    hpres.map_eq.symm ▸ hb'.aestronglyMeasurable
  change (∫ z, I z ∂(ek.prod dm)) = _
  simp_rw [heq]
  rw [integral_const_mul, ← integral_map hpres.measurable.aemeasurable hbMap, hpres.map_eq,
    integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, mul_assoc]

end Transport

section Canonical

variable {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T)

local notation "H" => fam.isIwasawaCompact_index hK fam.top
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom

/-- The conclusion of `TopSourceWeakPairingExpansionStatement` for the full-group scalar
`c`. -/
def TopSourceWeakPairingExpansionAt (c : ℝ) : Prop :=
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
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

omit [NumberField F] in
private theorem canonical_isEmpty_top_relativeSimpleRoots :
    IsEmpty (fam.relativeSimpleRoots fam.top : Type) := by
  classical
  exact ⟨fun a => (Finset.mem_filter.mp a.property).2
    ((ArthurTruncation.mem_simpleFinset _ _).mp (Finset.mem_filter.mp a.property).1)⟩

section WeakExpansion

local instance canonicalTopParabolicIsIso : IsIso (fam.p fam.top) := fam.isIso_topParabolic
attribute [local instance] isClosedImmersion_p

set_option maxHeartbeats 4100000 in
/-- The weak pairing expansion of `topSourceWeakPairingExpansion` holds with any transport
scalar as the full-group scalar. -/
theorem topSourceWeakPairingExpansionAt_of_scalar (c : ℝ≥0) (hC : 0 < c)
    (hPair : fam.IsTopPairingTransportScalar hK.isCompact c) :
    fam.TopSourceWeakPairingExpansionAt hK (c : ℝ) := by
  classical
  let : IsEmpty (fam.relativeSimpleRoots fam.top : Type) := fam.canonical_isEmpty_top_relativeSimpleRoots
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

end WeakExpansion

local instance canonicalTopClosedImmersion : IsClosedImmersion (pG).hom.hom.left :=
  fam.isClosedImmersion_p fam.top

/-- The conclusion of `TopSourceTruncationEstimateStatement` for the weights `vol`. -/
def TopSourceTruncationEstimateAtStatement (vol : Idx → ℝ) : Prop :=
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (φ Φ : A → ℂ), IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc pG (fam.iU fam.top) (fam.l fam.top) φ →
    Integrable (fam.truncatedPairingIntegrand 1 φ Φ) dg →
    (∀ Q : Idx, Q ≠ fam.top → fam.IsWeakConstantTerm hsmooth Kinf rho Q φ 0) →
    (∀ Q : Idx, Q ≠ fam.top → ∃ v, fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ v) →
  ∀ (hKP : IsIwasawaCompact pG K) (r : ParabolicRootPresentation pG (fam.l fam.top) (fam.a fam.top))
    (_ : Mono r.data.i.hom.hom.left) (_ : Fintype (relativeWeylGroup r.data.i))
    (_ : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left)
    (hA : IsSplitTorus (fam.A fam.top).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : ComplexCharacterParameter F P → A → ℂ),
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
  ∀ {n nT nZ : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (ec : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
    (eT : V fam.T ≃ₗ[ℝ] (Fin nT → ℝ))
    (eZ : RealCharacterDual F P ≃ₗ[ℝ] (Fin nZ → ℝ)),
    (∀ x, ec (imaginarySlice x) = imaginaryParameter F P (e x)) →
    (∃ R₀ > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
        dist (fam.truncatedPairing hK C T₀ (eT.symm t) 1 φ Φ)
          (fam.truncatedPairing hK C T₀ (eT.symm (t + s)) 1 φ Φ) ≤ B * Real.exp (-ε * ‖t‖)) →
    ∃ (R : ℝ) (L : ∀ Q : Idx, fam.AffineExponentLabels fam.top Q)
      (expansion : (Fin n → ℝ) → Z → ∀ Q : Idx, fam.UnitaryPairingExpansion Q)
      (omega : V fam.T → Z → (Fin n → ℂ) → ℂ) (DOmega : V fam.T → Z → Set (Fin n → ℂ)),
      let U := {x | ec (imaginarySlice x) ∈ fam.genericParameterRegion fam.top L}
      0 < R ∧ U = Set.univ ∧ IsOpen U ∧ Dense U ∧
      (∀ x ∈ U, ∀ z,
        fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK z
          (E (ec (imaginarySlice x))) Φ (expansion x z) ∧
        ∀ Q, (expansion x z Q).IsLabelledBy (L Q) (ec (imaginarySlice x))) ∧
      (∀ T, fam.IsRegularTruncationParameter R T → ∀ z,
        IsOpen (DOmega T z) ∧ Set.range (imaginarySlice (n := n)) ⊆ DOmega T z ∧
        DifferentiableOn ℂ (omega T z) (DOmega T z) ∧
        ∀ x ∈ U, omega T z (imaginarySlice x) = fam.regularizedPairing vol (expansion x z) T) ∧
      ∀ δ : ℝ, 0 < δ → ∀ Λ : Set (Fin n → ℝ), Bornology.IsBounded Λ →
        ∃ (B ε : ℝ) (k : ℕ), 0 < B ∧ 0 < ε ∧
        ∀ T, fam.IsRegularTruncationParameter R T →
        (∀ α ∈ simpleRelativeRoots fam.i fam.ν, δ * ‖eT T‖ ≤ eval fam.T α T) →
        ∀ z, ∀ x ∈ Λ,
          IntegrableOn (fam.truncatedPairingIntegrand z (E (ec (imaginarySlice x))) Φ)
            (fam.truncationRegion hK C T₀ T) dg ∧
          ‖fam.truncatedPairing hK C T₀ T z (E (ec (imaginarySlice x))) Φ - omega T z (imaginarySlice x)‖ ≤
            B * Real.exp (-ε * ‖eT T‖) * (1 + ‖eZ (characterLog F P z.val)‖ ^ k)

set_option maxHeartbeats 5300000 in
/-- `topSourceTruncationEstimate` with the full-group scalar given by a weak pairing
expansion. -/
theorem topSourceTruncationEstimateAt_of_expansion
    (hroot : (simpleRelativeRoots fam.i fam.ν).Nonempty) (hMax : IsMaximalCompactSubgroup F G K)
    (hC : C.compactSubgroup = K) (hcov : ArthurTruncation.IsRationalCovering C)
    (hcover : ∀ q : QG, ∃ T, q ∈ fam.truncationRegion hK C T₀ T)
    {c : ℝ} (hExp : fam.TopSourceWeakPairingExpansionAt hK c)
    (vol : Idx → ℝ) (hVol : vol fam.top = c⁻¹) :
    fam.TopSourceTruncationEstimateAtStatement hK C T₀ vol := by
  classical
  intro N d rho hsmooth hcalc hrho φ Φ hΦ hφ hInt hWeak hTest hKP r _ _ _ hA hT E hE
    n nT nZ e ec eT eZ hCoord hInc
  obtain ⟨R₀, hR₀, hInc⟩ := hInc
  obtain ⟨hTw, hTop⟩ := fam.topEisensteinContinuation hKP hMax hrho hφ r hA hT E hE
  have hTw' (lam : ComplexCharacterParameter F P) :
      E lam = (fam.isIwasawaCompact_index hK fam.top).parameterTwist φ lam := hTw lam
  let Im (x : Fin n → ℝ) := ec (imaginarySlice x)
  let I := ∫ q : QG, fam.truncatedPairingIntegrand 1 φ Φ q ∂dg
  let f (_ : V fam.T) (_ : Fin n → ℂ) := I
  let L (Q : Idx) : fam.AffineExponentLabels fam.top Q :=
    ⟨if Q = fam.top then 1 else 0, fun _ => 0, fun _ => 0⟩
  have hEmpty : IsEmpty (fam.relativeSimpleRoots fam.top : Type) :=
    ⟨fun a => (Finset.mem_filter.mp a.property).2
      ((ArthurTruncation.mem_simpleFinset _ _).mp (Finset.mem_filter.mp a.property).1)⟩
  have hNone (Q : Idx) (k : Fin (L Q).size) (a : fam.relativeSimpleRoots Q) : False := by
    by_cases hQ : Q = fam.top
    · subst Q
      exact hEmpty.false a
    · have hz : (L Q).size = 0 := ite_eq_right hQ
      exact Fin.elim0 (Fin.cast hz k)
  let U := {x : Fin n → ℝ | Im x ∈ fam.genericParameterRegion fam.top L}
  have hU : U = Set.univ := Set.eq_univ_of_forall fun x Q k a => (hNone Q k a).elim
  have hEw (x : Fin n → ℝ) : ∃ data : ∀ Q : Idx, fam.UnitaryPairingExpansion Q,
      fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 (E (Im x)) Φ data ∧
      (∀ Q, (data Q).IsLabelledBy (L Q) (Im x)) ∧
      ∀ T, fam.regularizedPairing vol data T = I := by
    have hTop' : fam.IsWeakConstantTerm hsmooth Kinf rho fam.top (E (Im x)) (E (Im x)) := by
      simpa only [Im, hCoord] using hTop (e x)
    have hProper (Q : Idx) (hQ : Q ≠ fam.top) :
        fam.IsWeakConstantTerm hsmooth Kinf rho Q (E (Im x)) 0 := by
      rw [hTw' _]
      have him : parameterRealPart F P (Im x) = 0 := by
        change parameterRealPart F P (ec (imaginarySlice x)) = 0
        rw [hCoord, parameterRealPart_imaginaryParameter]
      have hv := fam.topParameterTwistWeakConstantTerm Q (fam.isIwasawaCompact_index hK fam.top)
        rho hsmooth hMax hrho (Im x) him (hWeak Q hQ)
      simpa only [show (fam.isIwasawaCompact_index hK fam.top).parameterTwist 0 (Im x) = 0 from
        funext (fun g => zero_mul _)] using hv
    rw [hTw' _] at hTop' hProper ⊢
    obtain ⟨data, hd, ht, hp, hReg⟩ := hExp rho hsmooth hcalc φ Φ hφ hΦ hInt (Im x) hTop' hProper hTest
    refine ⟨data, hd, ?_, hReg vol hVol⟩
    intro Q lam hlam
    by_cases hQ : Q = fam.top
    · subst Q
      rw [ht] at hlam
      refine ⟨⟨0, by change 0 < (if fam.top = fam.top then 1 else 0); simp⟩, ?_⟩
      simpa only [L, AffineExponentLabels.label, LinearMap.zero_apply, zero_add] using
        (Finset.mem_singleton.mp hlam).symm
    · rw [hp Q hQ] at hlam
      exact (Finset.notMem_empty lam hlam).elim
  choose data hData hLabel hReg using hEw
  have hIntegrand (x : Fin n → ℝ) :
      fam.truncatedPairingIntegrand 1 (E (ec (imaginarySlice x))) Φ = fam.truncatedPairingIntegrand 1 φ Φ :=
    (hTw' _).symm ▸ fam.topParameterTwist_truncatedPairingIntegrand_one hK (Im x) φ Φ
  have hPairing (T : V fam.T) (x : Fin n → ℝ) :
      fam.truncatedPairing hK C T₀ T 1 (E (ec (imaginarySlice x))) Φ =
        fam.truncatedPairing hK C T₀ T 1 φ Φ := by
    simp only [truncatedPairing, hIntegrand]
  obtain ⟨ν, hν⟩ := hΦ.2.1
  let a (z : Z) (s : Fin n → ℂ) := fam.truncationCentralFactor fam.top z (ec s)
  let b (z : Z) := parameterPower F G (imaginaryParameter F G ν) (fam.centralPoint z)
  have hCentral (z : Z) : Differentiable ℂ (a z) ∧ ∀ x,
      fam.centralTranslate z (E (Im x)) = a z (imaginarySlice x) • E (Im x) ∧
      fam.centralTranslate z Φ = b z • Φ ∧ ‖a z (imaginarySlice x) * starRingEnd ℂ (b z)‖ = 1 := by
    refine ⟨fam.differentiable_truncationCentralFactor fam.top z ec, fun x => ?_⟩
    refine ⟨?_, fam.centralTranslate_of_unitary_centralCharacter ν hν z, ?_⟩
    · rw [hTw' _]
      exact fam.centralTranslate_parameterTwist fam.top (fam.isIwasawaCompact_index hK fam.top) hφ.2.1 (Im x) z
    · have hb : ‖b z‖ = 1 := by
        simp [b, parameterPower, Complex.norm_exp, complexParameterPairing_re, parameterRealPart_imaginaryParameter]
      rw [norm_mul, Complex.norm_conj, hb, mul_one]
      change ‖fam.truncationCentralFactor fam.top z (ec (imaginarySlice x))‖ = 1
      rw [hCoord]
      exact fam.norm_truncationCentralFactor_imaginary fam.top z (e x)
  have hf (T : V fam.T) : HasImaginaryHyperplanePresentation (f T) Set.univ := by
    intro x hx
    refine ⟨0, Fin.elim0, Set.univ, f T, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      isOpen_univ, mem_univ _, differentiableOn_const I, ?_⟩
    intro y hy
    simp only [Finset.prod_of_isEmpty, one_mul]
  have hContinuity (T : V fam.T) :
      Continuous (fun x : Fin n → ℝ => fam.truncatedPairing hK C T₀ T 1 (E (ec (imaginarySlice x))) Φ) ∧
      ∀ x : Fin n → ℝ, IntegrableOn (fam.truncatedPairingIntegrand 1 (E (ec (imaginarySlice x))) Φ)
        (fam.truncationRegion hK C T₀ T) dg := by
    refine ⟨?_, fun x => ?_⟩
    · simp only [hPairing]
      exact continuous_const
    · rw [hIntegrand]
      exact hInt.integrableOn
  obtain ⟨R, expansion, omega, DOmega, _, hR, ho, hd, he, hOmega, hb⟩ :=
    fam.truncationAnalyticAssembly hroot hK C T₀ vol fam.top rho hsmooth hcalc ec eT eZ E Φ R₀ L data
      Set.univ f a b hR₀ (fun Q k α => (hNone Q k α).elim) isOpen_univ dense_univ
      (by change _ = U; rw [hU, preimage_univ]) hCentral
      (fun x _ => ⟨hData x, hLabel x⟩)
      (fun T _ => hContinuity T)
      (fun T _ => ⟨differentiableOn_const I, hf T, fun x _ => (hReg x T).symm⟩)
      (by
        intro δ hδ Λ hΛ hBdd
        obtain ⟨B, ε, hB, hε, hBound⟩ := hInc δ hδ
        refine ⟨B, ε, hB, hε, fun x hx t ht s hs hT hst => ?_⟩
        simp only [hPairing, f, dist_sub_right]
        exact hBound t ht s hs hT hst)
      (by
        intro δ hδ β hβ hβc hβs
        let l := comap (fun t : Fin nT → ℝ => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ)
        let A₀ (t : Fin nT → ℝ) := fam.truncatedPairing hK C T₀ (eT.symm t) 1 φ Φ
        have h : Tendsto A₀ l (𝓝 I) := fam.characteristicSectorIntegralLimit hK C T₀ hC hcov hcover eT δ hδ
          (fam.truncatedPairingIntegrand 1 φ Φ) hInt
        have h₀ : Tendsto (fun t => A₀ t - I) l (𝓝 (I - I)) := h.sub tendsto_const_nhds
        rw [sub_self] at h₀
        have hLim := h₀.const_mul (∫ x, (β x : ℂ))
        rw [mul_zero] at hLim
        refine hLim.congr' (Eventually.of_forall fun t => ?_)
        simp only [hPairing, f, Complex.real_smul]
        exact (integral_mul_const (A₀ t - I) (fun x => (β x : ℂ))).symm)
  exact ⟨R, L, expansion, omega, DOmega, hR, hU, ho, hd, he, hOmega, hb⟩

/-- The conclusion of `FullSourceTruncationEstimateStatement` for the weights `vol`. -/
def FullSourceTruncationEstimateAtStatement (vol : Idx → ℝ) : Prop :=
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (φ Φ : A → ℂ), IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc pG (fam.iU fam.top) (fam.l fam.top) φ →
  ∀ (hKP : IsIwasawaCompact pG K) (r : ParabolicRootPresentation pG (fam.l fam.top) (fam.a fam.top))
    (_ : Mono r.data.i.hom.hom.left) (_ : Fintype (relativeWeylGroup r.data.i))
    (_ : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left)
    (hA : IsSplitTorus (fam.A fam.top).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : ComplexCharacterParameter F P → A → ℂ),
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
  ∀ {n nT nZ : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (ec : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
    (eT : V fam.T ≃ₗ[ℝ] (Fin nT → ℝ))
    (eZ : RealCharacterDual F P ≃ₗ[ℝ] (Fin nZ → ℝ)),
    (∀ x, ec (imaginarySlice x) = imaginaryParameter F P (e x)) →
    ∃ (R : ℝ) (L : ∀ Q : Idx, fam.AffineExponentLabels fam.top Q)
      (expansion : (Fin n → ℝ) → Z → ∀ Q : Idx, fam.UnitaryPairingExpansion Q)
      (omega : V fam.T → Z → (Fin n → ℂ) → ℂ) (DOmega : V fam.T → Z → Set (Fin n → ℂ)),
      let U := {x | ec (imaginarySlice x) ∈ fam.genericParameterRegion fam.top L}
      0 < R ∧ U = Set.univ ∧ IsOpen U ∧ Dense U ∧
      (∀ x ∈ U, ∀ z,
        fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK z
          (E (ec (imaginarySlice x))) Φ (expansion x z) ∧
        ∀ Q, (expansion x z Q).IsLabelledBy (L Q) (ec (imaginarySlice x))) ∧
      (∀ T, fam.IsRegularTruncationParameter R T → ∀ z,
        IsOpen (DOmega T z) ∧ Set.range (imaginarySlice (n := n)) ⊆ DOmega T z ∧
        DifferentiableOn ℂ (omega T z) (DOmega T z) ∧
        ∀ x ∈ U, omega T z (imaginarySlice x) = fam.regularizedPairing vol (expansion x z) T) ∧
      ∀ δ : ℝ, 0 < δ → ∀ Λ : Set (Fin n → ℝ), Bornology.IsBounded Λ →
        ∃ (B ε : ℝ) (k : ℕ), 0 < B ∧ 0 < ε ∧
        ∀ T, fam.IsRegularTruncationParameter R T →
        (∀ α ∈ simpleRelativeRoots fam.i fam.ν, δ * ‖eT T‖ ≤ eval fam.T α T) →
        ∀ z, ∀ x ∈ Λ,
          IntegrableOn (fam.truncatedPairingIntegrand z (E (ec (imaginarySlice x))) Φ)
            (fam.truncationRegion hK C T₀ T) dg ∧
          ‖fam.truncatedPairing hK C T₀ T z (E (ec (imaginarySlice x))) Φ - omega T z (imaginarySlice x)‖ ≤
            B * Real.exp (-ε * ‖eT T‖) * (1 + ‖eZ (characterLog F P z.val)‖ ^ k)

set_option maxHeartbeats 2400000 in
/-- `fullSourceTruncationEstimate` with the full-group scalar given by a weak pairing
expansion. -/
theorem fullSourceTruncationEstimateAt_of_expansion
    (hroot : (simpleRelativeRoots fam.i fam.ν).Nonempty) (hMax : IsMaximalCompactSubgroup F G K)
    (hC : C.compactSubgroup = K) (hcov : ArthurTruncation.IsRationalCovering C)
    (hcover : ∀ q : QG, ∃ T, q ∈ fam.truncationRegion hK C T₀ T)
    {c : ℝ} (hExp : fam.TopSourceWeakPairingExpansionAt hK c)
    (vol : Idx → ℝ) (hVol : vol fam.top = c⁻¹) :
    fam.FullSourceTruncationEstimateAtStatement hK C T₀ vol := by
  classical
  intro N d rho hsmooth hcalc hrho φ Φ hΦ hφ hKP r h₁ h₂ h₃ hA hT E hE
    n nT nZ e ec eT eZ hCoord
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst N
      obtain ⟨α, hα⟩ := hroot
      have hbt := congrArg Subtype.val (fam.standardIndex_eq_top_of_rank_zero rho hrho fam.bot)
      have hαb : α ∈ fam.bot.val := by
        rw [hbt]
        exact hα
      exact absurd hαb (Set.notMem_empty α)
    · exact h
  have hDec : AdelicAutomorphicExponentDecompositionStatement :=
    adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness
  have hCTAut : AdelicStandardConstantTermAutomorphyStatement := by
    intro F _ _ G _ _ _ _ K _ _ rho hsmooth _ hrho fam _ Q₁ Q₂ hQP f hf
    exact constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho hsmooth hrho
      Q₂ Q₁ hQP f hf
  -- Integrability of the untruncated pairing.
  have hChamber : TopSquareIntegrableChamberDecayStatement := by
    intro F _ _ G _ _ _ fam K hK N d rho hsmooth hcalc hMax hN hrho ψ hψ T₀ j hsetup
    exact squareIntegrableInducedFormAmbientDecay F G fam.connectedReductive K rho hsmooth hcalc
      hMax hrho hN fam hK fam.top ψ hψ T₀ j hsetup
  have hDecay : HasNormOneSiegelRapidDecay rho φ :=
    topSquareIntegrableNormOneDecayReduction hChamber F G fam K hK rho hsmooth hcalc hMax hN hrho
      φ hφ
  have hInt := fam.topCharacteristicPairingIntegrability hK rho hsmooth hcalc hMax hrho φ Φ hφ
    hDecay hΦ
  -- Vanishing of the weak constant terms of the inducing form.
  have hMaximal := squareIntegrableInducedFormRelativeWeakTermVanishing F G fam.connectedReductive
    K rho hsmooth hcalc hMax hrho hN fam hK fam.top φ hφ
  have hWeak : ∀ Q : Idx, Q ≠ fam.top → fam.IsWeakConstantTerm hsmooth Kinf rho Q φ 0 :=
    fam.properWeakTermVanishing rho hsmooth hDec hMax hrho hK φ hφ.1 hMaximal
  -- Existence of the weak constant terms of the test.
  have hTest : ∀ Q : Idx, Q ≠ fam.top → ∃ v, fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ v :=
    fun Q _ => logSquareIntegrableWeakConstantTermExistence_of_automorphy hCTAut hDec F G
      fam.connectedReductive K rho hsmooth hcalc hMax hrho fam hK Φ hΦ Q
  -- Comparable characteristic increments.
  obtain ⟨Ts, j, hsetup⟩ := exists_isSiegelAlgebraicSetup fam.connectedReductive fam.i
    fam.maximalSplit fam.ν fam.generic
  have hGrowth := squareIntegrableInducedFormSiegelGrowth F G K rho hsmooth hcalc hMax fam hK
    fam.top φ hφ Ts j hsetup
  have hDerivative (X : smoothModel F d) :
      fam.HasSiegelChamberGrowth j rho (adelicDirectionalValue hsmooth X φ) := by
    simpa only [adelicIteratedDirectionalValue_cons, adelicIteratedDirectionalValue_nil] using
      hGrowth [X]
  have hRemainder := relativeMaximalRemainderDecay F G fam Kinf rho hsmooth hN hrho fam.top φ hφ.1
    Ts j hsetup hDerivative
  have hForm : fam.HasSiegelChamberGrowth j rho φ := by
    simpa only [adelicIteratedDirectionalValue_nil] using hGrowth []
  have hRoot : fam.HasSiegelSimpleRootDecay j φ := by
    intro α τ Ω hΩ
    exact fam.exists_siegelRootDecay_of_weakTermVanishing j rho hsmooth Kinf hsetup hN hrho fam.top
      ⟨α.val, α.property⟩ hφ.1 hφ.2.1 (hMaximal α.val α.property) hForm
      (hRemainder ⟨α.val, α.property⟩) τ Ω hΩ
  have hΦGrowth : fam.HasSiegelChamberGrowth j rho Φ :=
    fam.hasSiegelChamberGrowth_of_logSquareIntegrable j rho logSquareIntegrableSiegelDerivativeBounds
      hsetup hN hrho hMax hK hΦ
  obtain ⟨hrat, -⟩ := fam.topInducingInvariance (fam.isIwasawaCompact_index hK fam.top) hφ
  have hφc : Continuous φ := (ofRationalSmoothFunction F G φ hrat hφ.1.2.1).val.property
  have hΦc : Continuous Φ := (ofRationalSmoothFunction F G Φ hΦ.1.1 hΦ.1.2.1).val.property
  have hInc := fam.characteristicPairingRootDecay hK C T₀ j rho hC hcov hsetup hrho hN φ Φ hφc hΦc
    (fun g hg x => hrat g hg x) (fun g hg x => hΦ.1.1 g hg x) hRoot hΦGrowth hInt eT
  exact fam.topSourceTruncationEstimateAt_of_expansion hK C T₀ hroot hMax hC hcov hcover hExp vol
    hVol rho hsmooth hcalc hrho φ Φ hΦ hφ hInt hWeak hTest hKP r h₁ h₂ h₃ hA hT E hE
    e ec eT eZ hCoord hInc

/-- **Derived positive-rank full-source estimate with the coroot Haar weights** (compare
Delorme 2023, Theorem 7.1, for `P = G`). In positive relative rank, for a maximal compact `K`
with minimal Iwasawa coverage, compact factors with compact subgroup `K` and rational
covering, characteristic regions covering the norm-one quotient, and coroot Haar weights
`vol`, the full-source comparison holds for `vol`. The compact need not be in good position
with respect to the minimal Levi subgroup, as Delorme assumes. -/
theorem fullSourceTruncationEstimate_of_haarWeight
    (hroot : (simpleRelativeRoots fam.i fam.ν).Nonempty) (hMax : IsMaximalCompactSubgroup F G K)
    (hC : C.compactSubgroup = K) (hcov : ArthurTruncation.IsRationalCovering C)
    (hcover : ∀ q : QG, ∃ T, q ∈ fam.truncationRegion hK C T₀ T)
    {vol : Idx → ℝ} (hvol : fam.IsTruncationHaarWeight hK vol) :
    fam.FullSourceTruncationEstimateAtStatement hK C T₀ vol := by
  obtain ⟨t, ht, hmass, hPair⟩ := fam.exists_topPairingTransportScalar_mass hK.isCompact
  exact fam.fullSourceTruncationEstimateAt_of_expansion hK C T₀ hroot hMax hC hcov hcover
    (fam.topSourceWeakPairingExpansionAt_of_scalar hK t ht hPair) vol
    (fam.top_eq_inv_of_isTruncationHaarWeight hK hvol t hmass)

end Canonical

end Langlands.Global.StandardParabolicFamily
