import Langlands.Automorphic.GeneralLinearBlockCompactIwasawaPairing
import Langlands.Automorphic.GeneralLinearBlockCoefficientRapidDecay
import Langlands.Automorphic.GeneralLinearCuspidalDatumAbsolutePeriodization
import Langlands.Automorphic.GeneralLinearCuspidalDatumCompactProfileSeparation
import Langlands.Automorphic.GeneralLinearCuspidalDatumCompactTests

/-! # Continuous Levi pairings detected by cuspidal-datum tests -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Topology
open scoped CategoryTheory.MonObj ComplexConjugate NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints GeneralLinearGroupPoints
  GeneralLinearStandardFamily AdelicBlockParabolic AdelicBlockScalarSections AdelicBlockEisensteinGeometry
  AdelicBlockDeterminantCharacter StandardParabolicFamily EisensteinConstantTerm
  PrimitiveAdelicHeight RepresentationGrowth PositiveRealTorus LeftCosetSpace

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = n)

local notation "G" => groupScheme (Fin n) (CommRingCat.of F)
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F n
local notation "B" => cuspidalDatumShape d hd
local notation "J" => blockIndex F n (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "p" => StandardParabolicFamily.p (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "l" => StandardParabolicFamily.l (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "K" => standardCompactPoints F n
local notation "KM" => standardCompact F n
local notation "e" => blockLeviAdelicEquiv F (cuspidalDatumShape d hd)
local notation "ΓP" => parabolicRationalNormOneSubgroup p
local notation "hΓP" => isDiscrete_parabolicRationalNormOneSubgroup p
local notation "D" => fundamentalDomain ΓP hΓP
local notation "dP" => haarQuotientMeasure ΓP hΓP
local notation "A₁" => normOneSubgroup F G
local notation "M₁" => normOneSubgroup F M
local notation "H" => relativePositiveSubgroup (l ≫ p) ((fam).a J)
local notation "rel" => (fam).relativeSplitPoint J
local notation "relP" => (fam).relativeParabolicSplitPoint J
local notation "X" => (fam).relativeSimpleRoots J → ℝ
local notation "bₓ" => ((fam).relativeSplitCoordinatesEquiv J).symm
local notation "leviMap" => AdelicGroupPoints.map F M G (l ≫ p)
local notation "N" => AdelicSubgroupPoints.adelicPoints F G
  (SubgroupFunctor.range ((fam).iU J ≫ p))
local notation "rho" => MatrixRepresentation.standard (Fin n) (CommRingCat.of F)
local notation "CF" => Langlands.Automorphic.GroupSchemeFunctions.ContinuousRationalFunctions F G
local notation "ct[" f "]" => (fam).constantTerm J (evaluate F G f)
local notation "dK" =>
  compactHaarProbability F G K (And.left (standardCompactPoints_isMaximalCompact F n))

private local instance (s : ℕ) : IsAffine (groupScheme (Fin s) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin s) _

private local instance (s : ℕ) : LocallyOfFiniteType (groupScheme (Fin s) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin s)).smooth
  inferInstance

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable (S : ∀ j, CuspidalOperatorRealization F (d j))

local notation "coeff" => blockCoefficient F B (datumRealizations d hd S)

/-- For a continuous rational input with a moderate-growth constant term, unfolded
cuspidal-datum tests detect all pure block pairings on the relative Iwasawa slices. -/
def GeneralLinearCuspidalDatumContinuousPairingSeparationStatement : Prop :=
  0 < n → (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
    ∀ f : CF, HasModerateGrowthFunction F G rho ct[f] →
    (∀ (φ : AdelicGL F n → ℂ) (h₀ : (Fin k → ℝ) → ℂ),
      IsCuspidalDatumSection d hd S φ → ContDiff ℝ (⊤ : ℕ∞) h₀ → HasCompactSupport h₀ →
      let integrand (g : A₁) := conj (cuspidalDatumProfileSection d hd φ h₀ g.val) * ct[f] g.val
      IntegrableOn integrand D Measure.haar ∧ ∫ g in D, integrand g ∂Measure.haar = 0) →
    ∀ (v : ∀ j, (S j).Space) (b : H) (u : K),
      (fam).leviPairing J ct[f] (rel b * u.val) (coeff v ∘ e) = 0

omit [CompactSpace (AdeleQuotient F)] in
private theorem quotient_pairing_of_fundamentalDomain (f : A → ℂ) (hf : Measurable f)
    (hInv : IsLeftInvariantUnder F G (rationalImage F p) f)
    (hInt : IntegrableOn (fun x : A₁ => f x.val) D Measure.haar)
    (hZero : ∫ x in D, f x.val ∂Measure.haar = 0) :
    Integrable (fun q : LeftCosetSpace ΓP => f q.out.val) dP ∧
      ∫ q : LeftCosetSpace ΓP, f q.out.val ∂dP = 0 := by
  let g (x : A₁) := f x.val
  let gQ (q : LeftCosetSpace ΓP) := g q.out
  have hg (r : A₁) (hr : r ∈ ΓP) (x : A₁) : g (r * x) = g x := by
    obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hr
    exact hInv _ ⟨y, rfl⟩ x.val
  have hEq : gQ ∘ mk ΓP = g :=
    funext (apply_out_mk ΓP hg)
  have hgQ : Measurable gQ :=
    measurable_from_quotient.mpr (hEq.symm ▸ (hf.comp measurable_subtype_coe))
  constructor
  · apply (integrable_quotientMeasure_iff ΓP Measure.haar D gQ hgQ.aestronglyMeasurable).mpr
    change IntegrableOn (gQ ∘ mk ΓP) D Measure.haar
    rw [hEq]
    exact hInt
  · change ∫ q, gQ q ∂quotientMeasure ΓP Measure.haar D = 0
    rw [integral_quotientMeasure ΓP Measure.haar D gQ hgQ.aestronglyMeasurable]
    change ∫ x in D, (gQ ∘ mk ΓP) x ∂Measure.haar = 0
    rw [hEq]
    exact hZero

private theorem coefficient_invariant (v : ∀ j, (S j).Space) :
    IsLeftInvariantUnder F M (rationalSubgroup F M) (coeff v ∘ e) := by
  rintro r ⟨q, rfl⟩ m
  let u := rationalNormOne F M q
  have hu := (blockLeviNormOneEquiv_rational F B u).mpr
    (show u ∈ rationalNormOneSubgroup F M from ⟨q, rfl⟩)
  change coeff v (e (u.val * m)) = coeff v (e m)
  rw [map_mul]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨rᵢ, hrᵢ⟩ := hu i
  have hi : adelicHomeomorph F ((B).size i)
      ((rationalNormOne F (groupScheme (Fin ((B).size i)) (CommRingCat.of F))) rᵢ).val = e u.val i :=
    (congrArg (fun z : normOneSubgroup F (groupScheme (Fin ((B).size i)) (CommRingCat.of F)) =>
      adelicHomeomorph F ((B).size i) z.val) hrᵢ).trans
        (adelicHomeomorph_blockLeviNormOneEquiv F B u i)
  let value := ContinuousRationalFunctions.evaluate F ((B).size i)
    ((datumRealizations d hd S i).toContinuous (v i))
  let qᵢ := rationalEquiv F ((B).size i) rᵢ
  have hrational : AdelicGL.rational F ((B).size i) qᵢ = e u.val i :=
    (adelicHomeomorph_rational F ((B).size i) rᵢ).symm.trans hi
  change value (e u.val i * e m i) = value (e m i)
  exact (congrArg (fun r => value (r * e m i)) hrational.symm).trans
    (((datumRealizations d hd S i).toContinuous (v i)).val.property qᵢ (e m i))

theorem generalLinearCuspidalDatumContinuousPairingSeparation :
    GeneralLinearCuspidalDatumContinuousPairingSeparationStatement d hd S := by
  classical
  intro hn hS f hGrowth hTest v
  let hG := isConnectedReductive_generalLinear F (Fin n)
  let hK := isIwasawaCompact_p F n J
  let rJ := (Fintype.equivFin ((fam).relativeSimpleRoots J)).symm
  obtain ⟨eJ, xJ, hRel, hDual, -⟩ := (fam).exists_relativeSplitHeightTransform J rJ
  obtain ⟨Φ, hΦi, hΦ⟩ := exists_cuspidalDatumCoordinates d hd hK rJ eJ xJ hRel hDual
  let xChart := (bₓ).trans xJ
  let toScheme (u : KM) : K := ⟨(adelicHomeomorph F n).symm u.val, by
    change adelicHomeomorph F n ((adelicHomeomorph F n).symm u.val) ∈ standardCompact F n
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact u.property⟩
  let kChart : K ≃ₜ KM :=
    { toFun := compactPointsMatrix F
      invFun := toScheme
      left_inv := fun u => Subtype.ext ((adelicHomeomorph F n).symm_apply_apply u.val)
      right_inv := fun u => Subtype.ext ((adelicHomeomorph F n).apply_symm_apply u.val)
      continuous_toFun := ((adelicHomeomorph F n).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((adelicHomeomorph F n).symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun u => (toScheme u).property) }
  let : MeasurableSpace (AdelicGL F n) := borel (AdelicGL F n)
  let : BorelSpace (AdelicGL F n) := ⟨rfl⟩
  let : BorelSpace K := inferInstanceAs (BorelSpace (K : Set A))
  let heightMeasure := Measure.map xChart (volume : Measure X)
  let angularMeasure := Measure.map kChart dK
  let : IsFiniteMeasureOnCompacts heightMeasure := ⟨fun s hs => by
    rw [Measure.map_apply xChart.continuous.measurable hs.isClosed.measurableSet]
    rw [← xChart.image_symm]
    exact (hs.image xChart.symm.continuous).measure_lt_top⟩
  let : heightMeasure.IsOpenPosMeasure := xChart.continuous.isOpenPosMeasure_map xChart.surjective
  let : IsProbabilityMeasure dK := compactHaarProbability_isProbabilityMeasure F G K
    (standardCompactPoints_isMaximalCompact F n).1
  let : (dK).IsHaarMeasure := compactHaarProbability_isHaarMeasure F G K
    (standardCompactPoints_isMaximalCompact F n).1
  let : IsFiniteMeasure angularMeasure := Measure.isFiniteMeasure_map dK kChart
  let : angularMeasure.IsOpenPosMeasure := kChart.continuous.isOpenPosMeasure_map kChart.surjective
  let ψ := coeff v ∘ e
  have hψ : Continuous ψ :=
    (continuous_finsetProd _ fun i _ =>
      (ContinuousRationalFunctions.continuous_evaluate F (d i + 1)
        ((S i).realization.toContinuous (v i))).comp (continuous_apply i)).comp (e).continuous
  have hψInv := coefficient_invariant d hd S v
  have hClosed : IsClosedSubgroup ((l ≫ p) ≫ rho) :=
    (((fam).isCompatible J).levi.isClosedSubgroup.comp
      ((fam).isCompatible J).parabolic.isClosedSubgroup).comp (by
        change IsClosedImmersion (𝟙 (G).X.left)
        infer_instance)
  have hDecay : HasRapidDecayOnNormOneRepresentatives ((l ≫ p) ≫ rho) ψ :=
    realizedBlockCoefficientRapidDecay F B d (fun _ => rfl) S v _ hn hClosed
  obtain ⟨-, -, hPairCont⟩ := (fam).leviPairingContinuity J rho hn f ψ hψ hψInv hGrowth hDecay
  let Λ (b : H) (u : K) := (fam).leviPairing J ct[f] (rel b * u.val) ψ
  let δ (b : H) := (fam).halfModulus J (relP b)
  let density (x : X) : ℂ := ((fam).relativeSplitCoordinateDensity J x).toReal
  have hδNonzero (b : H) : δ b ≠ 0 := parameterPower_ne_zero _ _
  have hDensity (x : X) : density x = (δ (bₓ x) ^ 2)⁻¹ :=
    (fam).relativePositiveDensity_toReal J (bₓ x)
  have hRelCont : Continuous rel := (leviMap).continuous.comp
    ((positivePointMap F M ((fam).A J) ((fam).a J)).continuous.comp continuous_subtype_val)
  have hRelPCont : Continuous relP := (AdelicGroupPoints.map F M P l).continuous.comp
    ((positivePointMap F M ((fam).A J) ((fam).a J)).continuous.comp continuous_subtype_val)
  have hδ : Continuous δ :=
    (InducedInnerProductIntegrable.continuous_parameterPower (halfModulusParameter F P)).comp hRelPCont
  have hDensityCont : Continuous density := by
    rw [show density = (fun x => (δ (bₓ x) ^ 2)⁻¹) from funext hDensity]
    exact ((hδ.comp (bₓ).continuous).pow 2).inv₀ (fun x => pow_ne_zero _ (hδNonzero (bₓ x)))
  let scalar (x : X) := density x * conj (δ (bₓ x))
  have hScalar : Continuous scalar :=
    hDensityCont.mul (Complex.continuous_conj.comp (hδ.comp (bₓ).continuous))
  have hScalarNonzero (x : X) : scalar x ≠ 0 := by
    exact mul_ne_zero (hDensity x ▸ inv_ne_zero (pow_ne_zero _ (hδNonzero (bₓ x))))
      ((map_ne_zero (starRingEnd ℂ)).2 (hδNonzero (bₓ x)))
  let weighted (z : EuclideanSpace ℝ (Fin (Fintype.card ((fam).relativeSimpleRoots J))) × KM) :=
    scalar (xChart.symm z.1) * Λ (xJ.symm z.1) (kChart.symm z.2)
  have hWeighted : Continuous weighted := by
    refine (hScalar.comp (xChart.symm.continuous.comp continuous_fst)).mul (hPairCont.comp ?_)
    exact (hRelCont.comp (xJ.symm.continuous.comp continuous_fst)).mul
      (continuous_subtype_val.comp (kChart.symm.continuous.comp continuous_snd))
  have hfRational : IsLeftInvariantUnder F G (rationalImage F p) (evaluate F G f) := by
    intro r hr g
    obtain ⟨q, rfl⟩ := rationalImage_le_rationalSubgroup p hr
    exact f.val.property q g
  obtain ⟨-, hCtInv, -⟩ := inducingConstantTermCovariance p ((fam).iU J)
    ((fam).isUnipotentRadical J) _ f.property hfRational
  change IsLeftInvariantUnder F G (rationalImage F p) ct[f] at hCtInv
  obtain ⟨c, hc, hFormula⟩ := generalLinearBlockCompactIwasawaPairing F B
  have hZero : weighted = 0 := by
    refine generalLinearCuspidalDatumCompactProfileSeparation F n Φ hΦi
      heightMeasure angularMeasure weighted hWeighted ?_
    intro a ha h₀ hh₀ hsupp
    obtain ⟨polynomial, finite, hPoly, ⟨L, hL, hLevel⟩, haEq⟩ := ha
    obtain ⟨φ, hSection, hAverage⟩ :=
      exists_cuspidalDatumSection_compactPolynomialAverage d hd S L hL v polynomial finite
        hPoly finite.continuous hLevel
    have ha' : (a : KM → ℂ) = compactPolynomialTest F polynomial finite := funext haEq
    rw [← ha'] at hAverage
    let profile := cuspidalDatumMellinProfile Φ h₀
    let test := cuspidalDatumProfileSection d hd φ h₀
    let weight (b : H) := δ b * profile (xJ b)
    let sectionOnPoints := φ ∘ adelicHomeomorph F n
    let height (g : A) := cuspidalDatumCentreProjection d
      (cuspidalDatumHeight d hd (adelicHomeomorph F n g))
    have hHeight (j : Fin k) (g : A) :
        height g j = realParameterPairing F P (relativeBlockParameter F B j) (hK.height g) :=
      cuspidalDatumCentreProjection_height d hd hK g j
    have hHeightCont : Continuous height := by
      apply continuous_pi
      intro j
      simp only [hHeight]
      exact (InducedInnerProductIntegrable.continuous_realParameterPairing _).comp hK.continuous_height
    have hSectionAuto := hSection.isAutomorphicOn hn hS hG.smoothDimension_spec
    have hTestCont : Continuous test := (hh₀.continuous.comp hHeightCont).mul hSectionAuto.2.1.1
    have hTestInv : IsLeftInvariantUnder F G (rationalImage F p) test := by
      intro r hr g
      have hInv : sectionOnPoints (r * g) = sectionOnPoints g :=
        hSectionAuto.1 r (rationalImage_le_parabolicQuotientSubgroup p ((fam).iU J) l
          ((fam).isCompatible J).levi ((fam).isUnipotentRadical J) hr) g
      have hH : height (r * g) = height g := by
        obtain ⟨u, rfl⟩ := hr
        funext j
        rw [hHeight, hHeight]
        exact congrArg (realParameterPairing F P (relativeBlockParameter F B j))
          (hK.height_rational_mul u g)
      change h₀ (height (r * g)) * sectionOnPoints (r * g) = h₀ (height g) * sectionOnPoints g
      rw [hH, hInv]
    have hTestUnip (u : N) (g : A) : test (u.val * g) = test g := by
      obtain ⟨z, hz⟩ := u.property
      change AdelicGroupPoints F ((fam).U J) at z
      change AdelicGroupPoints.map F ((fam).U J) G ((fam).iU J ≫ p) z = u.val at hz
      have hInv : sectionOnPoints (u.val * g) = sectionOnPoints g :=
        hSectionAuto.1 u.val (Subgroup.mem_sup_left ⟨z, hz⟩) g
      have hH : height (u.val * g) = height g := by
        funext j
        rw [hHeight, hHeight, ← hz, map_comp_apply_of_hom,
          hK.height_unipotent_mul ((fam).isUnipotentRadical J).1.isUnipotent]
      change h₀ (height (u.val * g)) * sectionOnPoints (u.val * g) =
        h₀ (height g) * sectionOnPoints g
      rw [hH, hInv]
    have hHalfOne (m : M₁) : leviHalfCharacter F B (e m.val) = 1 := by
      have hm := (mem_normOneSubgroup_iff_blockDeterminantNorm F B m.val).mp m.property
      apply (leviHalfCharacter_eq_one F B _).mpr
      rw [leviCharacter_apply]
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
      change blockDeterminantNorm F B i _ ^ (B).size j /
        blockDeterminantNorm F B j _ ^ (B).size i = 1
      rw [show blockDeterminantNorm F B i (e m.val) = 1 from hm i,
        show blockDeterminantNorm F B j (e m.val) = 1 from hm j, one_pow, one_pow, div_one]
    have hSlice (b : H) (m : M₁) (u : K) :
        test (leviMap m.val * (rel b * u.val)) =
          weight b * compactAverageSlice F B a (coeff v) (compactPointsMatrix F u) (e m.val) := by
      change h₀ (height (leviMap m.val * (rel b * u.val))) *
        sectionOnPoints (leviMap m.val * (rel b * u.val)) = _
      have hSplit : sectionOnPoints (leviMap m.val * (rel b * u.val)) =
          δ b * sectionOnPoints (leviMap m.val * u.val) :=
        (fam).splitComponentEquivariant_relativeLeviSlice J
          (hSection.isSplitComponentEquivariant hn hS) b m.val u.val
      rw [show ∀ g, height g = Φ (hK.mellinHeightCoordinates eJ g) from hΦ,
        (fam).mellinHeightCoordinates_relativeSplitSlice J hK eJ xJ hDual m b u, hSplit]
      have hCompactSlice : sectionOnPoints (leviMap m.val * u.val) =
          normalizedSlice F B φ (compactPointsMatrix F u) (e m.val) := by
        rw [normalizedSlice, hHalfOne, Units.val_one, inv_one, one_mul]
        exact congrArg φ (by
          rw [map_mul, ← leviEmbedding_leviPointsHom (F := F) B m.val]
          rfl)
      rw [hCompactSlice, hAverage]
      change profile (xJ b) * (δ b * _) = δ b * profile (xJ b) * _
      rw [← mul_assoc, mul_comm (profile (xJ b))]
    let integrand (g : A) := conj (test g) * ct[f] g
    have hIntegrand : Measurable integrand :=
      ((Complex.continuous_conj.comp hTestCont).mul ((fam).continuous_constantTerm J f)).measurable
    have hIntegrandInv : IsLeftInvariantUnder F G (rationalImage F p) integrand := by
      intro r hr g
      simp only [integrand, hTestInv r hr, hCtInv r hr]
    obtain ⟨hDomInt, hDomZero⟩ := hTest φ h₀ hSection hh₀ hsupp
    obtain ⟨hInt, hIntegralZero⟩ :=
      quotient_pairing_of_fundamentalDomain d hd integrand hIntegrand hIntegrandInv hDomInt hDomZero
    have hEq := hFormula rho hn f hGrowth a (coeff v) hψ hψInv hDecay
      test weight hTestCont.measurable hTestInv hTestUnip hSlice hInt
    rw [hIntegralZero] at hEq
    have hcℂ : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hVanishing := (mul_eq_zero.mp hEq.symm).resolve_left hcℂ
    rw [show heightMeasure = Measure.map xChart.toMeasurableEquiv volume from rfl,
      integral_map_equiv xChart.toMeasurableEquiv]
    change (∫ x : X, conj (profile (xChart x)) *
      (∫ u : KM, conj (a u) * weighted (xChart x, u) ∂angularMeasure)) = 0
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) hVanishing
    have hMap : (∫ u : KM, conj (a u) * weighted (xChart x, u) ∂angularMeasure) =
        ∫ u : K, conj (a (kChart u)) * weighted (xChart x, kChart u) ∂dK :=
      integral_map_equiv kChart.toMeasurableEquiv _
    change conj (profile (xChart x)) *
      (∫ u : KM, conj (a u) * weighted (xChart x, u) ∂angularMeasure) = _
    rw [hMap]
    change conj (profile (xChart x)) *
      (∫ u : K, conj (a (kChart u)) *
        (scalar (xChart.symm (xChart x)) * Λ (xJ.symm (xChart x)) (kChart.symm (kChart u))) ∂dK) =
      density x * (conj (weight (bₓ x)) * ∫ u : K, conj (a (kChart u)) * Λ (bₓ x) u ∂dK)
    have hB : xJ.symm (xChart x) = bₓ x := xJ.symm_apply_apply (bₓ x)
    simp only [hB, Homeomorph.symm_apply_apply]
    rw [show (fun u : K => conj (a (kChart u)) * (scalar x * Λ (bₓ x) u)) =
      (fun u : K => scalar x * (conj (a (kChart u)) * Λ (bₓ x) u)) by
        funext u
        ring, integral_const_mul]
    simp only [scalar, weight, xChart, Homeomorph.trans_apply, map_mul]
    ring
  intro b u
  have h := congrFun hZero (xJ b, kChart u)
  change scalar (xChart.symm (xJ b)) * Λ (xJ.symm (xJ b)) (kChart.symm (kChart u)) = 0 at h
  simpa only [Homeomorph.symm_apply_apply] using
    (mul_eq_zero.mp h).resolve_left (hScalarNonzero (xChart.symm (xJ b)))

end Langlands.Automorphic.DiscreteHeckeIsolation
