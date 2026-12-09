import Langlands.Covering.KazhdanPatterson.KPExceptionalSphericalFactor
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceScalarComparison
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalComparison
import Langlands.Covering.KazhdanPatterson.KPIwahoriLongestIntertwiner
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleHilbertShell
import Langlands.Covering.KazhdanPatterson.KPWhittakerTameExceptionalRank

/-! # The exceptional spherical Whittaker identity at a tame finite place -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option maxRecDepth 2000

namespace Langlands.KazhdanPatterson

open IsDedekindDomain KTheory NumberField ValuativeRel _root_.MeasureTheory
open GlobalClassFieldTheory.Reciprocity
open Langlands.Covering.GenuineAutomorphic Langlands.GroupTheory
open GeneralLinear (permutation permutationInversions)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap projection_sectionMap)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Local

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hD : IsKPNormalizedIntegralSplitData σ D hn) (P : KPPrincipalSeriesCharacter σ D ε)
  (hP : P.IsCanonicalTame σ D c)

local notation "I" => @OpenSubgroup.toSubgroup σ.Extension _ D.topology (kpLiftedUpperIwahori σ D)

include hA hσ hskew hD hP in
private theorem eq_smul_of_scalarValue_one_of_spherical
    {f e : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology; f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    (he : letI := D.topology; e ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    (t : ℂ) (ht : P.scalarValue hn f 1 = t * P.scalarValue hn e 1) :
    f = t • e := by
  let : TopologicalSpace σ.Extension := D.topology
  have he' : t • e ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range :=
    Submodule.smul_mem _ t he
  apply P.eq_of_scalarValue_permutation hA hσ hskew hD hP
  · apply (P.mem_fixedVectors_iff_scalarValue_mul f).mpr
    intro k hk y
    exact P.scalarValue_mul_of_mem_fixedVectors hn hf y hk.1
  · apply (P.mem_fixedVectors_iff_scalarValue_mul (t • e)).mpr
    intro k hk y
    exact P.scalarValue_mul_of_mem_fixedVectors hn he' y hk.1
  · intro w
    have hw := permutationSection_mem_range hD w
    have hfw := P.scalarValue_mul_of_mem_fixedVectors hn hf 1 hw
    have hew := P.scalarValue_mul_of_mem_fixedVectors hn he 1 hw
    rw [one_mul] at hfw hew
    rw [P.scalarValue_smul, Pi.smul_apply, smul_eq_mul, hfw, hew, ht]

include hA hσ hskew hD hP in
private theorem exists_exceptional_longestIntertwiner
    (hexc : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    (hunit : ∀ a b : Fˣ, a ∈ FML.unitGroup F → b ∈ FML.unitGroup F → H a b = 1)
    (htest : ∀ (a : Fˣ) (z : ℤ), FML.ord F (a : F) = z → ¬ (n : ℤ) ∣ z →
      ∃ u ∈ FML.unitGroup F, H u a ≠ 1)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1) (μ : @Measure F (borel F))
    (hμ : letI := borel F; μ.IsAddHaarMeasure)
    (hMass : (μ (FML.ringOfIntegers F : Set F)).toReal = 1)
    {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F Fin.revPerm)
    (hgK : g ∈ D.lift.range)
    (f e : letI := D.topology; (P.principalSeries hn).obj)
    (hf : letI := D.topology; f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    (he : letI := D.topology; e ∈ fixedVectors (P.principalSeries hn).obj.representation I)
    (hf1 : P.scalarValue hn f 1 = 1) (t : ℂ)
    (ht : (∏ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
      ((LocalField.residueCardinality F : ℂ)⁻¹) ^ j) = t) :
    letI : MeasurableSpace F := borel F
    letI : TopologicalSpace σ.Extension := D.topology
    let Q := P.weylTwist hg
    ∃ A : KPPrincipalSeriesIntertwiner hn P Q,
      HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μ) A ∧
      (Q.scalarValue hn (A e) 1 = 1 →
        ∀ x : σ.Extension, Q.scalarValue hn (A f) x = t * Q.scalarValue hn (A e) x) := by
  let : TopologicalSpace σ.Extension := D.topology
  have hnorm (a b : Fin (m + 1)) (hab : a < b) :=
    norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter σ H c hA hσ
      P.centralCharacter hexc hπ hab
  have hpow : P.PowerRootCondition hn π Fin.revPerm :=
    P.powerRootCondition_of_norm hn H c hA hσ fun a b hab _ => hnorm a b hab
  obtain ⟨A, hInt⟩ := exists_hasKPIntertwiningIntegral_coordinate hn μ hμ hπ _
    Fin.revPerm rfl P g hg hpow
  have hfA := map_mem_fixedVectors_of_intertwiner A hf
  have heA := P.longestIntertwiner_mem_fixedVectors hA hσ hskew hunit htest hD hP hexc hπ μ hμ
    hg hgK A hInt e he
  have hroot (ij : Fin (m + 1) × Fin (m + 1)) (hij : ij ∈ permutationInversions (m + 1) Fin.revPerm) :=
    hnorm ij.1 ij.2 ((GeneralLinear.mem_permutationInversions_iff _ _ _).mp hij).1
  have hsph := scalarValue_one_of_hasKPIntertwiningIntegral_spherical hn hD H hA hσ hunit htest
    hπ μ hμ _ Fin.revPerm rfl P hP g hg hgK hroot A hInt f hf
  have hFactor := kpLocalExceptionalSphericalFactor (F := F) σ H c hA hσ P.centralCharacter hexc hπ
  let Q := P.weylTwist hg
  have hfA1 : Q.scalarValue hn (A f) 1 = t := by
    simpa only [hMass, hf1, mul_one, hFactor, ht] using hsph
  refine ⟨A, hInt, fun heA1 x => ?_⟩
  have hscale : A f = t • A e :=
    eq_smul_of_scalarValue_one_of_spherical hn hA hσ hskew hD Q
      (hP.weylTwist hg hgK) hfA heA t
      (hfA1.trans ((mul_one t).symm.trans (congrArg (t * ·) heA1.symm)))
  rw [hscale, Q.scalarValue_smul, Pi.smul_apply, smul_eq_mul]

include hskew in
private theorem hilbert_intertwiner_unit_conditions [NeZero n]
    (ζ : (primitiveRoots n F).Nonempty) (hH : H = (KTheory.hilbertNormResiduePairing ζ)⁻¹)
    (hres : (n : 𝓀[F]) ≠ 0) :
    (∀ a b : Fˣ, a ∈ FML.unitGroup F → b ∈ FML.unitGroup F → H a b = 1) ∧
      ∀ (a : Fˣ) (z : ℤ), FML.ord F (a : F) = z → ¬ (n : ℤ) ∣ z →
        ∃ u ∈ FML.unitGroup F, H u a ≠ 1 := by
  have htest (a : Fˣ) (z : ℤ) (ha : FML.ord F (a : F) = z) :
      (∀ u ∈ FML.unitGroup F, H a u = 1) ↔ (n : ℤ) ∣ z :=
    hilbert_forall_unitGroup_eq_one_iff ζ (Or.inr hH) hres a ha
  refine ⟨fun a b ha hb => ((htest a 0 (FML.ord_unitGroup F a ha)).mpr (dvd_zero _)) b hb, ?_⟩
  intro a z ha hz
  classical
  by_contra h
  apply hz ((htest a z ha).mp fun u hu => ?_)
  have huone : H u a = 1 := not_not.mp fun hne => h ⟨u, hu, hne⟩
  rw [hskew u a, huone, inv_one]

end Local

namespace WeilHilbertSymbol

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (p : HeightOneSpectrum (𝓞 K)) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (m + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "v" => (Sum.inl p : NumberFieldPlace K)
set_option hygiene false in
local notation "F" => (HeightOneSpectrum.adicAbv K p).Completion

private theorem finitePlace_haar_sigmaFinite (μ : @Measure F (borel F))
    (hμ : IsKPPlaceHaar v μ) :
    letI : MeasurableSpace F := borel F
    SigmaFinite μ := by
  let : MeasurableSpace F := borel F
  let : μ.IsAddHaarMeasure := hμ.1
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let : LocallyCompactSpace F :=
    (isCompact_kpNumberFieldIntegralRings_inl p).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((isOpen_kpNumberFieldIntegralRings v).mem_nhds (kpNumberFieldIntegralRings v).zero_mem)
  exact SigmaFinite.of_isFiniteMeasureOnCompacts μ

set_option hygiene false in
local notation "D₀" => @kpNumberFieldAdelicCocycleData K _ _ n _ hζ (m + 1) c hc ρ J hJ s hs
set_option hygiene false in
local notation "E₀" => NormalizedTwoCocycle.Extension ((D₀).localCocycle v)
set_option hygiene false in
local notation "σ" => @kpFinitePlaceLocalCocycle K _ _ n _ hζ p (m + 1) c hc ρ
set_option hygiene false in
local notation "Φ" => @kpFinitePlaceCoverEquiv K _ _ n _ hζ p (m + 1) c hc ρ J hJ s hs
set_option hygiene false in
local notation "I₀" => kpLocalLiftedIwahori D₀ p
set_option hygiene false in
local notation "degreeNZ" => kpFinitePlace_natCast_ne_zero (n := n) p
set_option hygiene false in
local notation "hA₀" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
set_option hygiene false in
local notation "η" => kpFinitePlaceHilbertPairing hζ p
set_option hygiene false in
local notation "hA" => kpFinitePlace_rootsOfUnity_pow (n := n) p
set_option hygiene false in
local notation "w₀" => (Fin.revPerm (n := m + 1))

variable (hv : v ∈ kpNumberFieldTamePlaces (K := K) n)

include hv in
private theorem kpFinitePlaceHilbertUnitConditions :
    (∀ a b : Fˣ, a ∈ FML.unitGroup F → b ∈ FML.unitGroup F → η a b = 1) ∧
      ∀ (a : Fˣ) (z : ℤ), FML.ord F (a : F) = z → ¬ (n : ℤ) ∣ z →
        ∃ u ∈ FML.unitGroup F, η u a ≠ 1 := by
  have hres := kpFinitePlace_residue_natCast_ne_zero (n := n) p hv
  let ζv : (primitiveRoots n F).Nonempty := primitiveRoots_finitePlaceCompletion_nonempty hζ p
  have hη : η = (KTheory.hilbertNormResiduePairing ζv)⁻¹ := by
    rw [kpFinitePlaceHilbertPairing, kpFinitePlaceArithmeticPairing]
  exact hilbert_intertwiner_unit_conditions (H := η) (kpFinitePlaceHilbertPairing_swap hζ p) ζv hη hres

set_option hygiene false in
local notation "Dv" => @kpFinitePlaceIntegralSplitData K _ _ n _ (m + 1) hζ p c hc ρ J hJ s hs hv

variable {H : ∀ u, Subgroup ((D₀).localCocycle u).Extension}
  (hH : IsKPLocalMaximalAbelianFamily D₀ H)
  (hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀))
  (ω' : kpAdelicLocalProduct D₀ H →* ℂˣ)
  {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} (hC : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H)
  (hω' : ∀ z : kpPowerCenterPreimage D₀ c, ω' ⟨z.val, hC z.property⟩ = ω z)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n K))
  (hω : ∀ a : rootsOfUnity n K, ω ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩ =
    ε.val a)

set_option hygiene false in
local notation "χ" => kpLocalSphericalCharacter D₀ H hB ω' v
set_option hygiene false in
local notation "f₀" => kpLocalSphericalVector D₀ hA₀ v (H v) χ
set_option hygiene false in
local notation "e₀" => kpLocalLongestCellSection D₀ hA₀ v (H v) I₀ χ
set_option hygiene false in
local notation "L₀" => (D₀).liftedLevel v
set_option hygiene false in
local notation "T₀" => kpLocalTorusPreimage D₀ v
set_option hygiene false in
local notation "ϖ" => Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

private local instance : MeasurableSpace F := borel F
local instance : BorelSpace F := ⟨rfl⟩

include hv hH hω' hω in
/-- The kernel-coefficient identity at a tame finite place of positive rank, with the
one-place Whittaker correction as its scalar. -/
theorem kpFinitePlaceExceptionalSphericalWhittaker
    (hcoeff : ∀ (u : NumberFieldPlace K) (α : TypeARoot (m + 1 + 1)) (a b : (placeCompletion K u)ˣ),
      ρ u (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ u a b)⁻¹)
    (hex : IsKPAdelicExceptionalCharacter D₀ c ω)
    [∀ u, TopologicalSpace ((D₀).localCocycle u).Extension]
    (hOpen : IsOpen (L₀ : Set E₀)) (hproj : Continuous (projection ((D₀).localCocycle v)))
    (hT : L₀ ⊓ T₀ ≤ H v)
    (hχ : ∀ a : H v, a.val ∈ L₀ → χ a = 1)
    (μ : Measure F) (hμ : IsKPPlaceHaar v μ)
    (ψ : AddChar F Circle) (hψ : Continuous ψ)
    (hψO : ∀ x ∈ kpNumberFieldIntegralRings (K := K) v, ψ x = 1)
    (cv : E₀ → ℂ) (hcv : ∀ (a : H v) (u : E₀), u ∈ T₀ →
      cv (a.val * u) = (χ a : ℂ)⁻¹ * cv u)
    (hker : IsKPLocalLongKernelCoefficient D₀ hA₀ v μ ψ (H v) χ cv) :
    ∑ᶠ x : Quotient (QuotientGroup.rightRel ((H v).subgroupOf T₀)),
      cv (Quotient.out x).1 * kpLocalJacquetIntegral D₀ hA₀ v μ ψ f₀ (Quotient.out x).1 =
      kpWhittakerCorrection (m + 1) {v} * cv 1 := by
  let : μ.IsAddHaarMeasure := hμ.1
  let : TopologicalSpace (σ).Extension := (Dv).topology
  let P := kpFinitePlacePrincipalSeriesCharacter hζ p c hc ρ hJ s hs hH hv hB ω' hC hω' ε hω hχ
  have hσ := kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff p
  have hD := isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData hζ p c hc ρ hJ s hs hv
  have hP : P.IsCanonicalTame σ Dv c :=
    kpFinitePlacePrincipalSeriesCharacter_isCanonicalTame hζ p c hc ρ hJ s hs
      hH hv hB ω' hC hω' ε hω hχ hT hσ
  have hexc : IsKPExceptionalCharacter σ η c hA hσ P.centralCharacter :=
    kpFinitePlacePrincipalSeriesCharacter_isExceptional hζ p c hc ρ hJ s hs
      hH hv hB ω' hC hω' ε hω hχ hcoeff hex hσ
  have hI₀ := kpLocalLiftedIwahori_le_liftedLevel D₀ p
  have hIo := isOpen_kpLocalLiftedIwahori D₀ p hOpen hproj
  have hfCov := (kpLocalSphericalVector_mem_kpLocalInducedFunctions D₀ hA₀ v hv
    (hH.1 v) hχ hOpen).1
  have heCov := (kpLocalLongestCellSection_mem_kpLocalInducedFunctions D₀ hA₀ v hv
    (hH.1 v) hI₀ hχ hIo).1
  have hfInv (y k : E₀) (hk : k ∈ L₀) : f₀ (y * k) = f₀ y := by
    simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using
      kpLocalSphericalVector_mul D₀ hA₀ v χ hv (hH.1 v) hχ 1 1 ⟨k, hk⟩ y
  obtain ⟨f, hf, _⟩ := exists_kpFinitePlace_scalarValue_eq hζ p c hc ρ hJ s hs
    hv hH hB ω' hC hω' ε hω hχ f₀ hfCov (fun y k hk => hfInv y k (hI₀ hk))
  obtain ⟨e, he, heI⟩ := exists_kpFinitePlace_scalarValue_eq hζ p c hc ρ hJ s hs
    hv hH hB ω' hC hω' ε hω hχ e₀ heCov (fun y k hk => by
      simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using
        kpLocalLongestCellSection_mul D₀ hA₀ v hv (hH.1 v) hI₀ hχ 1 1 ⟨k, hk⟩ y)
  have hfK : f ∈ fixedVectors (P.principalSeries degreeNZ).obj.representation (Dv).lift.range := by
    apply (P.mem_fixedVectors_iff_scalarValue_mul f).mpr
    intro k hk y
    rw [hf, Function.comp_apply, Function.comp_apply, map_mul]
    exact hfInv _ _ ((kpFinitePlaceCoverEquiv_symm_mem_integralLevel_iff hζ p c hc ρ hJ s hs hv k).mpr hk)
  let g := sectionMap σ (permutation (m + 1) F w₀)
  have hg : projection σ g = permutation (m + 1) F w₀ := projection_sectionMap _ _
  have hgK : g ∈ (Dv).lift.range := permutationSection_mem_range hD w₀
  have hπ : FML.ord F ((ϖ : Fˣ) : F) = 1 := LocalField.ord_uniformizer F
  have hskew : ∀ a b, η b a = (η a b)⁻¹ := kpFinitePlaceHilbertPairing_swap hζ p
  obtain ⟨hunit, htest⟩ := kpFinitePlaceHilbertUnitConditions hζ p hv
  let t := kpWhittakerCorrection (m + 1) {v}
  have hMass : (μ (FML.ringOfIntegers F : Set F)).toReal = 1 := by
    apply (congrArg ENNReal.toReal ?_).trans ENNReal.toReal_one
    change μ ((valuation F).integer : Set F) = 1
    rw [← kpNumberFieldIntegralRings_finite_eq p]
    exact hμ.2
  have hFn1 : P.scalarValue degreeNZ f 1 = 1 := by
    have h : P.scalarValue degreeNZ f 1 = f₀ 1 := by
      simpa only [Function.comp_apply, map_one] using congrFun hf 1
    exact h.trans (kpLocalSphericalVector_one D₀ hA₀ v χ hv (hH.1 v) hχ)
  have ht := kpFinitePlaceWhittakerCorrection (K := K) p (m + 1)
  obtain ⟨A, hInt, hCompare⟩ := exists_exceptional_longestIntertwiner degreeNZ hA hσ
    hskew hD P hP hexc hunit htest hπ μ hμ.1 hMass hg hgK f e hfK heI hFn1 t ht
  let Q := P.weylTwist hg
  have hμsf : SigmaFinite μ := finitePlace_haar_sigmaFinite (K := K) p μ hμ
  have hTransport := @kpFinitePlace_scalarValue_longIntegral K _ _ n _ m
    hζ p c hc ρ J hJ s hs hv _ P μ hμsf g rfl hg A
  have hTf := hTransport hInt f f₀ hf
  have hTe := hTransport hInt e e₀ he
  have hev : Q.scalarValue degreeNZ (A e) 1 = 1 := by
    have h : Q.scalarValue degreeNZ (A e) 1 = kpLocalLongIntertwiningIntegral D₀ hA₀ v μ e₀ 1 := by
      simpa only [map_one] using (hTe 1).2
    exact h.trans (@kpLocalLongestCellSection_integral_values K _ _ n _ (m + 1) _ _
      D₀ hA₀ v (H v) I₀ χ hv (hH.1 v)
      (by simpa only [inf_comm] using hT) hI₀ hχ
      (exists_lowerTriangular_mul_integral_upperUnipotent_of_mem_kpLocalLiftedIwahori D₀ p hv)
      (kpLocalUpperUnipotentLift_mem_kpLocalLiftedIwahori D₀ p hA₀ hv) μ hμsf hμ.2 ψ hψO).1
  have hI (y : E₀) :
      kpLocalLongIntertwiningIntegral D₀ hA₀ v μ f₀ y =
        t * kpLocalLongIntertwiningIntegral D₀ hA₀ v μ e₀ y :=
    (hTf y).2.symm.trans ((hCompare hev (Φ y)).trans (congrArg (t * ·) (hTe y).2))
  exact kpLocalSphericalWhittaker_of_liftedIwahori D₀ (H := H) hH hA₀ p hv hOpen hproj hT hχ
    μ hμ ψ hψ hψO t (fun y => (hTf y).1) (fun y => (hTe y).1) hI cv hcv hker

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
