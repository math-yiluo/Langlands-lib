import Langlands.Global.AdelicProperBruhatNormOneFibrePairings
import Langlands.Global.AdelicNestedNormOneLeviTests
import Langlands.Global.AdelicLeviCompactFibreIntegrability
import Langlands.Global.AdelicLeviSliceOrthogonality

/-! # Orthogonality of nested normalized slices from norm-one Levi fibres -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {I J : StandardIndex F G fam.i fam.ν} (hIJ : I ≤ J)
  {K : Subgroup (AdelicGroupPoints F G)} {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

attribute [local instance] isClosedImmersion_p

local notation "M" => fam.M J
local notation "MI" => fam.M I
local notation "low" => fam.intrinsicStandardFamily J
local notation "L" => fam.intrinsicStandardIndex J I hIJ
local notation "ML" => (low).M L
local notation "PL" => (low).P L
local notation "e" => fam.intrinsicNestedLeviIso J I hIJ
local notation "iJ" => (fam.l J ≫ fam.p J)
local notation "iI" => (fam.l I ≫ fam.p I)
local notation "iL" => ((low).l L ≫ (low).p L)
local notation "incJ" => map F M G iJ
local notation "incI" => map F MI G iI
local notation "incL" => map F ML M iL
local notation "KM" => K.comap (incJ).toMonoidHom
local notation "KI" => K.comap (incI).toMonoidHom
local notation "KL" => (KM).comap (incL).toMonoidHom
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "rhoM" => rho.restrict iJ
local notation "hsM" => fam.leviSmooth J
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM
local notation "A" => AdelicGroupPoints F G
local notation "B" => AdelicGroupPoints F M
local notation "QI" => NormOneRationalQuotient F MI
local notation "QL" => NormOneRationalQuotient F ML
local notation "dI" => normOneRationalQuotientHaarMeasure F MI
local notation "dL" => normOneRationalQuotientHaarMeasure F ML

private local instance nestedFibreAffineHom (Q : StandardIndex F G fam.i fam.ν) : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance nestedFibreAffine (Q : StandardIndex F G fam.i fam.ν) : IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance nestedFibreFinite (Q : StandardIndex F G fam.i fam.ν) : LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q
private local instance nestedFibreLowerAffine : IsAffine (ML).X.left := (low).affineM L
private local instance nestedFibreLowerFinite : LocallyOfFiniteType (ML).X.hom := (low).finiteTypeM L

/-- An automorphic split-character eigenfunction on the inner parabolic quotient
that is orthogonal on every norm-one inner Levi fibre has orthogonal normalized
slices along the corresponding parabolic inside the outer Levi. -/
def NestedLeviFibreOrthogonalityStatement : Prop :=
  0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  ∀ (hMaxM : IsMaximalCompactSubgroup F M KM), IsMaximalCompactSubgroup F MI KI →
    IsMaximalCompactSubgroup F ML KL →
  ∀ (f : A → ℂ) (χ : fam.positiveSplitComponent I → ℂ),
    fam.IsAutomorphicOn hsmooth Kinf rho I f →
    (∀ a : fam.positiveSplitComponent I, fam.normalizedAction I a.val f = χ a • f) →
    fam.HasNormOneLeviFibreOrthogonality I rho (K := K) f →
  ∀ (y : fam.relativeSimpleRoots J → ℝ) (k : K),
    (low).IsSquareIntegrableOrthogonal KM hMaxM.1 rhoM hsM hcM L (fam.normalizedRelativeLeviSlice y k f)

set_option maxHeartbeats 2000000 in
/-- Translation by the relative split point acts on the split-character eigenfunction by its
half-modulus and character value. -/
private theorem nestedFibre_halfModulusShift (f : A → ℂ) (χ : fam.positiveSplitComponent I → ℂ)
    (hχ : ∀ a : fam.positiveSplitComponent I, fam.normalizedAction I a.val f = χ a • f)
    (y : fam.relativeSimpleRoots J → ℝ) (g : A) :
    f (fam.relativeSplitAdelicPoint J y * g) =
      (fam.halfModulus I (fam.liftedRelativeSplitPoint hIJ y).val *
        χ (fam.liftedRelativeSplitPoint hIJ y)) * f g := by
  let z := fam.liftedRelativeSplitPoint hIJ y
  have hζ : map F (fam.P I) G (fam.p I) z.val = fam.relativeSplitAdelicPoint J y :=
    (fam.map_splitLift hIJ _).trans (fam.map_relativeParabolicSplitPoint J y)
  have he := congrFun (hχ z) g
  change parameterPower F (fam.P I) (-halfModulusParameter F (fam.P I)) z.val *
    f (map F (fam.P I) G (fam.p I) z.val * g) = χ z * f g at he
  rw [parameterPower_neg] at he
  change (fam.halfModulus I z.val)⁻¹ * f (map F (fam.P I) G (fam.p I) z.val * g) = _ at he
  rw [← hζ, mul_assoc, ← he, ← mul_assoc,
    mul_inv_cancel₀ (show fam.halfModulus I z.val ≠ 0 from parameterPower_ne_zero _ _), one_mul]

/-- The intrinsic Levi isomorphism is compatible with the inclusions into the ambient group. -/
private theorem nestedFibre_leviInclusion (q : normOneSubgroup F ML) :
    incI (normOnePointsIso e q).val = incJ (incL q.val) := by
  rw [show (normOnePointsIso e q).val = map F ML MI (e).hom q.val from rfl,
    ← map_comp_apply_of_hom, ← map_comp_apply_of_hom, fam.intrinsicNestedLeviIso_hom_comp J I hIJ]

set_option maxHeartbeats 2000000 in
/-- The normalized relative slice at a norm-one point of the inner Levi times a compact point. -/
private theorem nestedFibre_sliceEval (hMaxM : IsMaximalCompactSubgroup F M KM) (f : A → ℂ)
    (χ : fam.positiveSplitComponent I → ℂ)
    (hχ : ∀ a : fam.positiveSplitComponent I, fam.normalizedAction I a.val f = χ a • f)
    (y : fam.relativeSimpleRoots J → ℝ) (k : K) (q : normOneSubgroup F ML) (a : KM) :
    fam.normalizedRelativeLeviSlice y k f (incL q.val * a.val) =
      ((fam.halfModulus J (fam.relativeParabolicSplitPoint J
          ((fam.relativeSplitCoordinatesEquiv J).symm y)))⁻¹ *
        (fam.halfModulus I (fam.liftedRelativeSplitPoint hIJ y).val *
          χ (fam.liftedRelativeSplitPoint hIJ y))) *
      f (incI (normOnePointsIso e q).val * (incJ a.val * k.val)) := by
  have hm : incL q.val * a.val ∈ normOneSubgroup F M := (normOneSubgroup F M).mul_mem
    (mapNormOne F ML M iL q).property (compactSubgroup_le_normOneSubgroup F M KM hMaxM.1 a.property)
  rw [fam.normalizedRelativeLeviSlice_of_mem_normOne J y k f hm, map_mul, fam.nestedFibre_leviInclusion hIJ q,
    show fam.relativeSplitAdelicPoint J y * (incJ (incL q.val) * incJ a.val) * k.val =
      fam.relativeSplitAdelicPoint J y * (incJ (incL q.val) * (incJ a.val * k.val)) by
        simp only [mul_assoc],
    fam.nestedFibre_halfModulusShift hIJ f χ hχ y]
  ring

set_option maxHeartbeats 2000000 in
/-- The pairing integrand of a normalized slice, evaluated at a fixed representative. -/
private theorem nestedFibre_pairingEval (hMaxM : IsMaximalCompactSubgroup F M KM) (f : A → ℂ)
    (χ : fam.positiveSplitComponent I → ℂ)
    (hχ : ∀ a : fam.positiveSplitComponent I, fam.normalizedAction I a.val f = χ a • f)
    (y : fam.relativeSimpleRoots J → ℝ) (k : K) (φ : B → ℂ) (a : KM) (q : QL) :
    (low).squareIntegrablePairingIntegrand KM L 1 φ (fam.normalizedRelativeLeviSlice y k f) (a, q) =
      starRingEnd ℂ ((fam.halfModulus J (fam.relativeParabolicSplitPoint J
          ((fam.relativeSplitCoordinatesEquiv J).symm y)))⁻¹ *
        (fam.halfModulus I (fam.liftedRelativeSplitPoint hIJ y).val *
          χ (fam.liftedRelativeSplitPoint hIJ y))) *
      (φ (incL (q.out : normOneSubgroup F ML).val * a.val) *
        starRingEnd ℂ (f (incI (normOnePointsIso e (q.out : normOneSubgroup F ML)).val *
          (incJ a.val * k.val)))) := by
  simp only [squareIntegrablePairingIntegrand, map_one, one_mul]
  rw [fam.nestedFibre_sliceEval hIJ hMaxM f χ hχ y k q.out a, map_mul]
  ring

set_option maxHeartbeats 3000000 in
/-- For a fixed compact point the inner Levi pairing is the transported fibre pairing. -/
private theorem nestedFibre_fibreOrthogonal (hMaxM : IsMaximalCompactSubgroup F M KM) (f : A → ℂ)
    (χ : fam.positiveSplitComponent I → ℂ)
    (hχ : ∀ a : fam.positiveSplitComponent I, fam.normalizedAction I a.val f = χ a • f)
    (hAut : fam.IsAutomorphicOn hsmooth Kinf rho I f)
    (hFib : fam.HasNormOneLeviFibreOrthogonality I rho (K := K) f)
    (y : fam.relativeSimpleRoots J → ℝ) (k : K) (φ : B → ℂ) (a : KM)
    (hψ : IsAutomorphicFunctionOn F MI (fam.leviSmooth I)
        (adelicDifferentialCommutator_of_smooth F MI (fam.leviSmooth I)) (rationalSubgroup F MI)
        ((KI).comap (ofInfinite F MI).toMonoidHom) (rho.restrict iI)
        ((low).normalizedLeviFibre L φ a.val ∘ map F MI ML (e).inv) ∧
      IsLeftInvariantUnder F MI (RestrictionSplitCentre.canonicalSubgroup F MI)
        ((low).normalizedLeviFibre L φ a.val ∘ map F MI ML (e).inv))
    (ha : MemLp (normOneRationalRestriction
      ((low).normalizedLeviFibre L φ a.val ∘ map F MI ML (e).inv)) 2 dI) :
    Integrable (fun q : QL => (low).squareIntegrablePairingIntegrand KM L 1 φ
        (fam.normalizedRelativeLeviSlice y k f) (a, q)) dL ∧
      ∫ q, (low).squareIntegrablePairingIntegrand KM L 1 φ
        (fam.normalizedRelativeLeviSlice y k f) (a, q) ∂dL = 0 := by
  have hFInv : IsLeftInvariantUnder F MI (rationalSubgroup F MI) (fun m =>
      ((low).normalizedLeviFibre L φ a.val ∘ map F MI ML (e).inv) m *
        starRingEnd ℂ (f (incI m * (incJ a.val * k.val)))) := by
    rintro _ ⟨r, rfl⟩ m
    beta_reduce
    rw [hψ.1.1 _ ⟨r, rfl⟩ m, map_mul, mul_assoc]
    exact congrArg (fun z => ((low).normalizedLeviFibre L φ a.val ∘ map F MI ML (e).inv) m *
      starRingEnd ℂ z) (hAut.1 _ (Subgroup.mem_sup_right ⟨r, rfl⟩) _)
  obtain ⟨hInt, hZero⟩ := hFib (⟨incJ a.val, a.property⟩ * k)
    ((low).normalizedLeviFibre L φ a.val ∘ map F MI ML (e).inv) hψ.1 hψ.2 ha
  have hInt' : Integrable (normOneRationalRestriction (fun m =>
      ((low).normalizedLeviFibre L φ a.val ∘ map F MI ML (e).inv) m *
        starRingEnd ℂ (f (incI m * (incJ a.val * k.val))))) dI := hInt
  have hZero' : ∫ q, normOneRationalRestriction (fun m =>
      ((low).normalizedLeviFibre L φ a.val ∘ map F MI ML (e).inv) m *
        starRingEnd ℂ (f (incI m * (incJ a.val * k.val)))) q ∂dI = 0 := hZero
  obtain ⟨t, _, ht⟩ := normOneQuotientIsoHaar (F := F) e
  have hMP : MeasurePreserving (normOneQuotientIso (F := F) e) dL ((t : ℝ≥0∞) • dI) :=
    ⟨(normOneQuotientIso e).measurable, ht⟩
  have hInv (m : AdelicGroupPoints F ML) : map F MI ML (e).inv (map F ML MI (e).hom m) = m := by
    rw [← map_comp_apply_of_hom, (e).hom_inv_id]
    change m ≫ 𝟙 (ML).X = m
    exact Category.comp_id _
  have hTrans (q : QL) : (low).squareIntegrablePairingIntegrand KM L 1 φ
      (fam.normalizedRelativeLeviSlice y k f) (a, q) =
      starRingEnd ℂ ((fam.halfModulus J (fam.relativeParabolicSplitPoint J
          ((fam.relativeSplitCoordinatesEquiv J).symm y)))⁻¹ *
        (fam.halfModulus I (fam.liftedRelativeSplitPoint hIJ y).val *
          χ (fam.liftedRelativeSplitPoint hIJ y))) *
      normOneRationalRestriction (fun m =>
        ((low).normalizedLeviFibre L φ a.val ∘ map F MI ML (e).inv) m *
          starRingEnd ℂ (f (incI m * (incJ a.val * k.val)))) (normOneQuotientIso e q) := by
    have hcomp := congrFun (normOneRationalRestriction_comp_iso e _ hFInv) q
    rw [Function.comp_apply] at hcomp
    rw [fam.nestedFibre_pairingEval hIJ hMaxM f χ hχ y k φ a q, ← hcomp]
    simp only [normOneRationalRestriction, Function.comp_apply, hInv,
      (low).normalizedLeviFibre_of_normOne L φ a.val, leviFibre]
    rfl
  have hfun : (fun q : QL => (low).squareIntegrablePairingIntegrand KM L 1 φ
      (fam.normalizedRelativeLeviSlice y k f) (a, q)) = fun q =>
      starRingEnd ℂ ((fam.halfModulus J (fam.relativeParabolicSplitPoint J
          ((fam.relativeSplitCoordinatesEquiv J).symm y)))⁻¹ *
        (fam.halfModulus I (fam.liftedRelativeSplitPoint hIJ y).val *
          χ (fam.liftedRelativeSplitPoint hIJ y))) *
      normOneRationalRestriction (fun m =>
        ((low).normalizedLeviFibre L φ a.val ∘ map F MI ML (e).inv) m *
          starRingEnd ℂ (f (incI m * (incJ a.val * k.val)))) (normOneQuotientIso e q) :=
    funext hTrans
  rw [hfun]
  refine ⟨(hMP.integrable_comp_of_integrable (hInt'.smul_measure_nnreal (c := t))).const_mul _, ?_⟩
  rw [integral_const_mul, hMP.integral_comp (normOneQuotientIso e).measurableEmbedding,
    integral_smul_measure, hZero', smul_zero, mul_zero]

set_option maxHeartbeats 3000000 in
/-- The pairing integrand of a normalized slice is integrable on the product of the compact
group and the norm-one inner Levi quotient, given almost-everywhere fibre integrability. -/
private theorem nestedFibre_pairingIntegrable (hMax : IsMaximalCompactSubgroup F G K)
    (hMaxM : IsMaximalCompactSubgroup F M KM) (f : A → ℂ)
    (χ : fam.positiveSplitComponent I → ℂ)
    (hχ : ∀ a : fam.positiveSplitComponent I, fam.normalizedAction I a.val f = χ a • f)
    (hAut : fam.IsAutomorphicOn hsmooth Kinf rho I f)
    (y : fam.relativeSimpleRoots J → ℝ) (k : K) (φ : B → ℂ)
    (hφ : IsSquareIntegrableInducedForm KM hMaxM.1 rhoM hsM hcM ((low).p L) ((low).iU L) ((low).l L) φ)
    (hF : ∀ᵐ a ∂(compactHaarProbability F M KM hMaxM.1), Integrable (fun q : QL =>
      (low).squareIntegrablePairingIntegrand KM L 1 φ (fam.normalizedRelativeLeviSlice y k f) (a, q)) dL) :
    Integrable ((low).squareIntegrablePairingIntegrand KM L 1 φ (fam.normalizedRelativeLeviSlice y k f))
      ((low).squareIntegrablePairingMeasure KM hMaxM.1 L) := by
  classical
  let : CompactSpace KM := isCompact_iff_compactSpace.mp hMaxM.1
  let : IsProbabilityMeasure (compactHaarProbability F M KM hMaxM.1) :=
    compactHaarProbability_isProbabilityMeasure F M KM hMaxM.1
  let : IsFiniteMeasure dL :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F ML
      ((low).isCompatible L).levi.isConnectedReductive
  obtain ⟨Dφ, hDφ, hLevelφ⟩ := hφ.1.2.1.2.2
  obtain ⟨Df, hDf, hLevelf⟩ := hAut.2.1.2.2
  obtain ⟨n, kφ, a, _, _, hφDec⟩ := exists_maximalCompact_rightTranslate_decomposition KM hMaxM
    hφ.1.2.1.1 hφ.1.2.2.1 Dφ hDφ hLevelφ
  obtain ⟨m, kf, b, _, _, hfDec⟩ := exists_maximalCompact_rightTranslate_decomposition K hMax
    hAut.2.1.1 hAut.2.2.1 Df hDf hLevelf
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (fam.halfModulus J (fam.relativeParabolicSplitPoint J
      ((fam.relativeSplitCoordinatesEquiv J).symm y)))⁻¹ *
        (fam.halfModulus I (fam.liftedRelativeSplitPoint hIJ y).val *
          χ (fam.liftedRelativeSplitPoint hIJ y)) := ⟨_, rfl⟩
  let basis (ij : Fin n × Fin m) (q : QL) : ℂ :=
    φ (incL (q.out : normOneSubgroup F ML).val * (kφ ij.1).val) *
      starRingEnd ℂ (f (incI (normOnePointsIso e (q.out : normOneSubgroup F ML)).val * (kf ij.2).val))
  let V := Submodule.span ℂ (range basis)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range basis)
  have hV (z : KM) : (fun q => (low).squareIntegrablePairingIntegrand KM L 1 φ
      (fam.normalizedRelativeLeviSlice y k f) (z, q)) ∈ V := by
    have hκ : incJ z.val * k.val = ((⟨incJ z.val, z.property⟩ : K) * k).val := rfl
    have he : (fun q => (low).squareIntegrablePairingIntegrand KM L 1 φ
        (fam.normalizedRelativeLeviSlice y k f) (z, q)) = ∑ ij : Fin n × Fin m,
        (starRingEnd ℂ c * (a ij.1 z * starRingEnd ℂ (b ij.2 ((⟨incJ z.val, z.property⟩ : K) * k)))) •
          basis ij := by
      funext q
      rw [fam.nestedFibre_pairingEval hIJ hMaxM f χ hχ y k φ z q, ← hc, hκ, hφDec z,
        hfDec ((⟨incJ z.val, z.property⟩ : K) * k), map_sum, Finset.sum_mul_sum, Finset.mul_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul]
      ring
    rw [he]
    exact V.sum_mem fun ij _ => V.smul_mem _ (Submodule.subset_span ⟨ij, rfl⟩)
  have hcont (q : QL) : Continuous fun z : KM => (low).squareIntegrablePairingIntegrand KM L 1 φ
      (fam.normalizedRelativeLeviSlice y k f) (z, q) := by
    simp only [fam.nestedFibre_pairingEval hIJ hMaxM f χ hχ y k φ _ q]
    exact continuous_const.mul ((hφ.1.2.1.1.comp (continuous_const.mul continuous_subtype_val)).mul
      (Complex.continuous_conj.comp (hAut.2.1.1.comp (continuous_const.mul
        (((incJ).continuous.comp continuous_subtype_val).mul continuous_const)))))
  exact (Langlands.Analysis.integrable_compactProduct_of_ae_fibres
    (compactHaarProbability F M KM hMaxM.1) dL V
    (fun z q => (low).squareIntegrablePairingIntegrand KM L 1 φ
      (fam.normalizedRelativeLeviSlice y k f) (z, q)) hV hcont hF).2

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 750000 in
theorem nestedLeviFibreOrthogonality : fam.NestedLeviFibreOrthogonalityStatement hIJ rho hsmooth (K := K) := by
  classical
  intro hN hrho hMax hMaxM hMaxI hMaxL f χ hAut hχ hFib y k
  let rP := fam.intrinsicNestedParabolicHom hIJ
  let χL (a : (low).positiveSplitComponent L) :=
    χ ⟨map F PL (fam.P I) rP a.val, fam.intrinsicNestedParabolicHom_positive hIJ a.property⟩
  apply (low).leviSliceOrthogonality L hMaxM.1 rhoM hsM hcM (fam.normalizedRelativeLeviSlice y k f) χL
  · intro a
    rw [fam.normalizedRelativeLeviSlice_normalizedAction hIJ y k f a.val,
      hχ ⟨map F PL (fam.P I) rP a.val, fam.intrinsicNestedParabolicHom_positive hIJ a.property⟩]
    funext m
    simp only [χL, normalizedRelativeLeviSlice, Pi.smul_apply, smul_eq_mul]
    ring
  intro φ hφ
  obtain ⟨hψ, hLp⟩ := fam.nestedNormOneLeviTests hIJ rho hN hrho hMaxM hMaxI hMaxL φ hφ
  have hF : ∀ᵐ a ∂(compactHaarProbability F M KM hMaxM.1),
      Integrable (fun q : QL => (low).squareIntegrablePairingIntegrand KM L 1 φ
        (fam.normalizedRelativeLeviSlice y k f) (a, q)) dL ∧
      ∫ q, (low).squareIntegrablePairingIntegrand KM L 1 φ
        (fam.normalizedRelativeLeviSlice y k f) (a, q) ∂dL = 0 := by
    filter_upwards [hLp] with a ha
    exact fam.nestedFibre_fibreOrthogonal hIJ rho hsmooth hMaxM f χ hχ hAut hFib y k φ a (hψ a) ha
  exact ⟨fam.nestedFibre_pairingIntegrable hIJ rho hsmooth hMax hMaxM f χ hχ hAut y k φ hφ
    (hF.mono fun _ hz => hz.1), hF.mono fun _ hz => hz.2⟩

end Langlands.Global.StandardParabolicFamily
