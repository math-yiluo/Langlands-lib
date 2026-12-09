import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Covering.CentralCoverEisensteinStatements
import Langlands.Covering.KazhdanPatterson.KPCoverBorelContinuationTransport
import Langlands.Covering.KazhdanPatterson.KPCoverBorelFunctionalEquation
import Langlands.Covering.KazhdanPatterson.KPCoverBorelRootHyperplanes
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering

/-! # Bernstein–Lapid continuation for compact-finite KP Borel sections

The main result is `kpCoverEisensteinInstance_of_cover`: the theorem on finite central
coverings `CoverEisensteinTheoremStatement` implies its compact-finite Kazhdan–Patterson
instance `KPCoverEisensteinInstanceStatement`. The implication is recorded as
`KPCoverEisensteinInstanceReductionStatement`. -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField Topology
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "G" => kpLinearScheme K r
local notation "fam" => family K r
local notation "b" => kpBorelIndex K r
local notation "P" => StandardParabolicFamily.P (family K r) (kpBorelIndex K r)
local notation "M" => StandardParabolicFamily.M (family K r) (kpBorelIndex K r)
local notation "U" => StandardParabolicFamily.U (family K r) (kpBorelIndex K r)
local notation "A₀" => StandardParabolicFamily.A (family K r) (kpBorelIndex K r)
local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "uStd" => StandardParabolicFamily.iU (family K r) (kpBorelIndex K r)
local notation "lStd" => StandardParabolicFamily.l (family K r) (kpBorelIndex K r)
local notation "aStd" => StandardParabolicFamily.a (family K r) (kpBorelIndex K r)
local notation "Rpr" => StandardParabolicFamily.rootPresentation (family K r) (kpBorelIndex K r)
local notation "hA" => kpBorelSplitComponent_isSplitTorus (K := K) (r := r)
local notation "hT" => kpBorelDiagonal_isSplitTorus (K := K) (r := r)
local notation "Kstd" => AdelicBlockEisensteinGeometry.standardCompactPoints K r
local notation "hK" => isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)
local notation "Kinf" => kpArchimedeanCompact K r
local notation "e" => kpBorelParameterEquiv K r

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpBorelMonoFactor (I : StandardIndex K G (fam).i (fam).ν) :
    Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  ((fam).rootPresentation I).mono_groupHom_f

private local instance kpBorelWeylFintype : Fintype (relativeWeylGroup (family K r).i) :=
  let := (fam).connectedReductive.finite_relativeWeylGroup (fam).i (fam).maximalSplit
  Fintype.ofFinite _

private local instance : MeasurableSpace (Adeles K) := borel _

private theorem kpBorel_positive_closed_representation :
    ∃ (N : ℕ) (rho : MatrixRepresentation G (Fin N)), 0 < N ∧ IsClosedSubgroup rho := by
  let std := MatrixRepresentation.standard (Fin r) (CommRingCat.of K)
  have hstd : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let hs := (fam).connectedReductive.smoothDimension_spec
  obtain ⟨N, rho, hN, hrho, _⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup std hstd hs
      (adelicDifferentialCommutator_of_smooth K G hs)
  exact ⟨N, rho, hN, hrho⟩

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : A, a ^ n = 1)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "π" => kpCoverProjection D
local notation "σ₀" => kpCoverRationalLift D σ
local notation "j₀" => kpStandardBorelUnipotentLift D hpowers
local notation "Γ" => kpStandardBorelCoverSubgroup D σ hpowers

section Section

variable {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

set_option maxHeartbeats 1400000 in
private theorem kpBorel_eisensteinContinuation_of_cover
    (hBL : CoverEisensteinMeromorphicContinuationStatement.{u, max u w})
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (hfK : IsInfiniteSubgroupFinite π Kinf f) :
    letI := D.adelicTopology
    ∃ E' : (Fin r → ℂ) → E → ℂ,
      IsKPEisensteinContinuation p (kpEisensteinSeries D σ) f E' ∧
      IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc π σ₀ E'
        (IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range Kinf rho) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have hAut := isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections
    D σ c hOpen hπ hpowers hσ rho hN hrho hsmooth hcalc hω hl
    ((mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ).mpr ⟨hf, hfK⟩)
  rw [kpArchimedeanCompact_eq_comap_ofInfinite] at hAut
  obtain ⟨E', hE', hFr⟩ := hBL K G P M U A₀ pStd uStd lStd aStd Rpr hA hT
    (fam).connectedReductive ((fam).isUnipotentRadical b) E π σ₀ j₀
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ) (isRationalLift_kpCoverRationalLift D σ hσ)
    (isUnipotentLift_kpStandardBorelUnipotentLift D hpowers hOpen hπ σ hσ)
    Kstd hK rho hN hrho hsmooth hcalc f
    (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact K r) hAut
  refine ⟨fun ν => E' (e ν),
    (isKPEisensteinContinuation_iff_character D c σ hOpen hπ hpowers hσ hf E').mpr hE', ?_⟩
  intro ν₀
  obtain ⟨V, hν₀, R, L, hL, F', Dom, hMer, hEq⟩ := hFr r e ν₀
  refine ⟨V, hν₀, R, L, hL, F', Dom, hMer, fun ν hν => ⟨(hEq ν hν).1, ?_⟩⟩
  simpa only [range_kpCoverRationalLift, kpArchimedeanCompact_eq_comap_ofInfinite] using (hEq ν hν).2

set_option maxHeartbeats 1500000 in
include rho hN hrho hsmooth hcalc in
private theorem kpBorel_intertwiningExpansion_of_cover
    (hBL : CoverIntertwiningMeromorphicContinuationStatement.{u, max u w})
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) (s : Equiv.Perm (Fin r))
    {ε : A →* ℂˣ} {ω ω' : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hConj : IsConjugateCharacter (σ (permGL K s)) ω ω')
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (hfK : IsInfiniteSubgroupFinite π Kinf f)
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar) :
    HasKPBorelIntertwiningSectionExpansion D c σ s hOpen hπ hpowers hσ ω' f := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have hAut := isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections
    D σ c hOpen hπ hpowers hσ rho hN hrho hsmooth hcalc hω hl
    ((mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ).mpr ⟨hf, hfK⟩)
  rw [kpArchimedeanCompact_eq_comap_ofInfinite] at hAut
  let wPoint := permPoint (CommRingCat.of K) s
  have hj := isUnipotentLift_kpStandardBorelUnipotentLift D hpowers hOpen hπ σ hσ
  obtain ⟨k, ψ, a, Dom, hψ, ha, R, hR⟩ :=
    hBL K G P M U P M U A₀ pStd uStd lStd aStd Rpr hA hT
      pStd uStd lStd (kpBorelLeviProjection K r) wPoint (kpBorelLeviWeylMap K r s)
      (fam).connectedReductive ((fam).isUnipotentRadical b) ((fam).isCompatible b).parabolic
      ((fam).isUnipotentRadical b) ((fam).isCompatible b).levi
      ((fam).isIso_subgroupMultiplication_levi_radical b) (levi_comp_kpBorelLeviProjection K r)
      (isWeylConjugation_kpBorelLeviWeylMap K r s) E π σ₀ j₀ j₀
      (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
      (isRationalLift_kpCoverRationalLift D σ hσ) hj hj Kstd hK hK rho hsmooth hcalc f
      (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact K r) hrho hAut
  apply hasKPBorelIntertwiningSectionExpansion_of_automorphic D c σ s hOpen hπ hpowers hσ
    rho hsmooth hcalc hf hConj haar hhaar
  obtain ⟨R', hR'⟩ := kpBorel_exists_kpRegularThreshold K r R
  refine ⟨k, ψ, fun i ν => a i (e ν), e ⁻¹' Dom,
    fun i => ?_, fun i => (ha i).comp_linearEquiv e, R', fun ν hν g => ?_⟩
  · rw [kpArchimedeanCompact_eq_comap_ofInfinite, kpStandardBorelCoverSubgroup]
    exact hψ i
  · change _ = ∑ i, a i (e ν) * ψ i g
    rw [kpBorelParameterEquiv_apply]
    exact hR _ (hR' ν hν) g

set_option maxHeartbeats 1300000 in
omit [Finite A] in
private theorem kpBorel_eisenstein_regular_character
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : E → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (EP : (Fin r → ℂ) → E → ℂ)
    (hEP : IsKPEisensteinContinuation p (kpEisensteinSeries D σ) f EP) :
    ∃ R : ℝ, ∀ lam, (Rpr).IsRegularParameter hA hT R lam →
      EP ((e).symm lam) = eisensteinSeries hK π σ₀ f lam :=
  (isKPEisensteinContinuation_iff_character D c σ hOpen hπ hpowers hσ hf
    (fun lam => EP ((e).symm lam))).mp (by simpa only [LinearEquiv.symm_apply_apply] using hEP)

set_option maxHeartbeats 1500000 in
omit [Finite A] in
private theorem kpBorel_intertwining_regular_character
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) (s : Equiv.Perm (Fin r))
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : E → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar)
    (M' : (Fin r → ℂ) → E → ℂ)
    (hM' : letI := D.adelicTopology
      IsKPIntertwiningContinuation p
        (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) haar s)
        s f M') :
    ∃ R : ℝ, ∀ lam, (Rpr).IsRegularParameter hA hT R lam →
      ∀ g : E,
        intertwiningOperator hK hK π σ₀ uStd lStd uStd j₀ (kpBorelLeviWeylMap K r s)
          (kpBorelLeviProjection K r) (permPoint (CommRingCat.of K) s) f lam g =
        M' ((e).symm lam) g := by
  let := D.adelicTopology
  obtain ⟨R, hR⟩ :=
    (isKPIntertwiningContinuation_iff_character D c σ hOpen hπ hpowers hσ s hf
      haar hhaar (fun lam => M' ((e).symm lam))).mp
        (by simpa only [LinearEquiv.symm_apply_apply] using hM')
  refine ⟨R, fun lam hlam g => ?_⟩
  obtain ⟨ν, rfl⟩ := (e).surjective lam
  have heq := congrFun (hR _ hlam).symm g
  change kpStandardBorelIntertwiningOperator D σ hpowers s f ((e).symm (e ν)) g =
    M' ((e).symm (e ν)) g at heq
  rw [LinearEquiv.symm_apply_apply] at heq ⊢
  rw [kpBorelParameterEquiv_apply]
  exact heq

set_option maxHeartbeats 2000000 in
include rho hN hrho hsmooth hcalc in
private theorem kpBorel_compactTargetFunctionalEquation_of_cover
    (hBL : CoverEisensteinFunctionalEquationStatement.{u, max u w})
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) (s : Equiv.Perm (Fin r))
    {ε : A →* ℂˣ} {ω ω' : kpPowerCenterPreimage D c →* ℂˣ} {l l' : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hω' : IsKPEisensteinCharacter D c σ ε ω') (hl' : IsKPEisensteinExponent D c ω' l')
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (hfK : IsInfiniteSubgroupFinite π Kinf f)
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar)
    (EP : (Fin r → ℂ) → E → ℂ) (DP : Set (Fin r → ℂ))
    (hEPm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP)
    (hEPc : IsKPEisensteinContinuation p (kpEisensteinSeries D σ) f EP) :
    IsKPBorelFunctionalEquationOn D σ s hOpen hπ hpowers hσ haar f EP DP
      (kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ ω') := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  intro k ψ coeff Dc hψ hcm hIc EQ DQ hEQm hEQc ν hν hw g
  let EP₀ (lam : ComplexCharacterParameter K P) := EP ((e).symm lam)
  let a (i : Fin k) (lam : ComplexCharacterParameter K P) := coeff i ((e).symm lam)
  let EQ₀ (i : Fin k) (lam : ComplexCharacterParameter K P) := EQ i ((e).symm lam)
  have hAut := isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections
    D σ c hOpen hπ hpowers hσ rho hN hrho hsmooth hcalc hω hl
    ((mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ).mpr ⟨hf, hfK⟩)
  have hAut' (i : Fin k) := isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections
    D σ c hOpen hπ hpowers hσ rho hN hrho hsmooth hcalc hω' hl' (hψ i)
  rw [kpArchimedeanCompact_eq_comap_ofInfinite] at hAut hAut'
  have hj := isUnipotentLift_kpStandardBorelUnipotentLift D hpowers hOpen hπ σ hσ
  have hEPm₀ (x : E) : IsMeromorphicInCoordinatesOn (fun lam => EP₀ lam x) (e '' DP) :=
    (isMeromorphicInCoordinatesOn_kpBorelParameterEquiv_symm_iff (K := K) _ DP).mpr (hEPm x)
  have ham (i : Fin k) : IsMeromorphicInCoordinatesOn (a i) (e '' Dc) :=
    (isMeromorphicInCoordinatesOn_kpBorelParameterEquiv_symm_iff (K := K) _ Dc).mpr (hcm i)
  have hEQm₀ (i : Fin k) (x : E) : IsMeromorphicInCoordinatesOn (fun lam => EQ₀ i lam x) (e '' DQ) :=
    (isMeromorphicInCoordinatesOn_kpBorelParameterEquiv_symm_iff (K := K) _ DQ).mpr (hEQm i x)
  have hEPc₀ := kpBorel_eisenstein_regular_character D c σ hOpen hπ hpowers hσ hf EP hEPc
  have hEQc₀ (i : Fin k) := kpBorel_eisenstein_regular_character D c σ hOpen hπ hpowers hσ
    ((mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ).mp (hψ i)).1 (EQ i) (hEQc i)
  have hIc₀ := kpBorel_intertwining_regular_character D c σ hOpen hπ hpowers hσ s hf
    haar hhaar _ hIc
  have hWeyl :
      weylParameter lStd (kpBorelLeviWeylMap K r s) (kpBorelLeviProjection K r) (e ν) =
        e (kpWeylParameter s ν) := by
    simpa only [kpBorelParameterEquiv_apply] using weylParameter_kpBorelParameter K r s ν
  have hν₀ : e ν ∈ (e '' DP) ∩ (e '' Dc) := ⟨⟨ν, hν.1, rfl⟩, ⟨ν, hν.2, rfl⟩⟩
  have hw₀ : weylParameter lStd (kpBorelLeviWeylMap K r s) (kpBorelLeviProjection K r) (e ν) ∈
      e '' DQ := by rw [hWeyl]; exact ⟨_, hw, rfl⟩
  have heq := hBL K G P M U P M U A₀ A₀ pStd uStd lStd aStd Rpr hA hT
    pStd uStd lStd aStd Rpr hA hT (kpBorelLeviProjection K r)
    (permPoint (CommRingCat.of K) s) (kpBorelLeviWeylMap K r s) (fam).connectedReductive
    ((fam).isUnipotentRadical b) ((fam).isUnipotentRadical b) (levi_comp_kpBorelLeviProjection K r)
    (isWeylConjugation_kpBorelLeviWeylMap K r s) E π σ₀ j₀ j₀
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
    (isRationalLift_kpCoverRationalLift D σ hσ) hj hj Kstd hK hK rho hsmooth hcalc f
    (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact K r) hrho hAut
    EP₀ (e '' DP) hEPm₀ hEPc₀ k ψ a (e '' Dc) hAut' ham hIc₀
    EQ₀ (e '' DQ) hEQm₀ hEQc₀ (e ν) hν₀ hw₀ g
  simpa only [EP₀, a, EQ₀, hWeyl, LinearEquiv.symm_apply_apply] using heq

set_option maxHeartbeats 1800000 in
include rho hN hrho hsmooth hcalc in
private theorem kpBorel_eisensteinRootHyperplanes_of_cover
    (hBL : CoverEisensteinRootHyperplaneStatement.{u, max u w})
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (hfK : IsInfiniteSubgroupFinite π Kinf f)
    (EP : (Fin r → ℂ) → E → ℂ) (DP : Set (Fin r → ℂ))
    (hEPm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP)
    (hEPc : IsKPEisensteinContinuation p (kpEisensteinSeries D σ) f EP) :
    IsKPRootHyperplaneBounded EP DP := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let EP₀ (lam : ComplexCharacterParameter K P) := EP ((e).symm lam)
  have hAut := isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections
    D σ c hOpen hπ hpowers hσ rho hN hrho hsmooth hcalc hω hl
    ((mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ).mpr ⟨hf, hfK⟩)
  rw [kpArchimedeanCompact_eq_comap_ofInfinite] at hAut
  have hEPm₀ (x : E) : IsMeromorphicInCoordinatesOn (fun lam => EP₀ lam x) (e '' DP) :=
    (isMeromorphicInCoordinatesOn_kpBorelParameterEquiv_symm_iff (K := K) _ DP).mpr (hEPm x)
  have hEPc₀ := kpBorel_eisenstein_regular_character D c σ hOpen hπ hpowers hσ hf EP hEPc
  have hRoots : IsKPBorelCharacterRootHyperplaneBounded K r EP₀ (e '' DP) := fun ν₀ =>
    hBL K G P M U A₀ pStd uStd lStd aStd Rpr hA hT (fam).connectedReductive
      ((fam).isUnipotentRadical b) E π σ₀ j₀ (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
      (isRationalLift_kpCoverRationalLift D σ hσ)
      (isUnipotentLift_kpStandardBorelUnipotentLift D hpowers hOpen hπ σ hσ)
      Kstd hK rho hsmooth hcalc f
      (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact K r) hrho hAut
      EP₀ (e '' DP) hEPm₀ hEPc₀ r e ν₀
  simpa only [EP₀, LinearEquiv.symm_apply_apply, Set.preimage_image_eq _ (e).injective] using
    isKPRootHyperplaneBounded_of_character K r hRoots

set_option maxHeartbeats 1800000 in
include rho hN hrho hsmooth hcalc in
private theorem kpBorel_intertwiningRootHyperplanes_of_cover
    (hBL : CoverIntertwiningRootHyperplaneStatement.{u, max u w})
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) (s : Equiv.Perm (Fin r))
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (hfK : IsInfiniteSubgroupFinite π Kinf f)
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar)
    {k : ℕ} (ψ : Fin k → E → ℂ) (coeff : Fin k → (Fin r → ℂ) → ℂ) (Dc : Set (Fin r → ℂ))
    (hcm : ∀ i, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (coeff i) Dc)
    (hIc : letI := D.adelicTopology
      IsKPIntertwiningContinuation p
        (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) haar s)
        s f (fun ν g => ∑ i, coeff i ν * ψ i g)) :
    IsKPRootHyperplaneBounded (fun ν g => ∑ i, coeff i ν * ψ i g) Dc := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let a (i : Fin k) (lam : ComplexCharacterParameter K P) := coeff i ((e).symm lam)
  have hAut := isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections
    D σ c hOpen hπ hpowers hσ rho hN hrho hsmooth hcalc hω hl
    ((mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ).mpr ⟨hf, hfK⟩)
  rw [kpArchimedeanCompact_eq_comap_ofInfinite] at hAut
  have hj := isUnipotentLift_kpStandardBorelUnipotentLift D hpowers hOpen hπ σ hσ
  have ham (i : Fin k) : IsMeromorphicInCoordinatesOn (a i) (e '' Dc) :=
    (isMeromorphicInCoordinatesOn_kpBorelParameterEquiv_symm_iff (K := K) _ Dc).mpr (hcm i)
  have hIc₀ := kpBorel_intertwining_regular_character D c σ hOpen hπ hpowers hσ s hf
    haar hhaar _ hIc
  have hRoots : IsKPBorelCharacterRootHyperplaneBounded K r
      (fun lam g => ∑ i, a i lam * ψ i g) (e '' Dc) := fun ν₀ =>
    hBL K G P M U P M U A₀ pStd uStd lStd aStd Rpr hA hT
      pStd uStd lStd (kpBorelLeviProjection K r) (permPoint (CommRingCat.of K) s) (kpBorelLeviWeylMap K r s)
      (fam).connectedReductive ((fam).isUnipotentRadical b) ((fam).isCompatible b).parabolic
      ((fam).isUnipotentRadical b) ((fam).isCompatible b).levi
      ((fam).isIso_subgroupMultiplication_levi_radical b) (levi_comp_kpBorelLeviProjection K r)
      (isWeylConjugation_kpBorelLeviWeylMap K r s) E π σ₀ j₀ j₀
      (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
      (isRationalLift_kpCoverRationalLift D σ hσ) hj hj Kstd hK hK rho hsmooth hcalc f
      (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact K r) hrho hAut
      k ψ a (e '' Dc) ham hIc₀ r e ν₀
  simpa only [a, LinearEquiv.symm_apply_apply, Set.preimage_image_eq _ (e).injective] using
    isKPRootHyperplaneBounded_of_character K r hRoots

end Section

set_option maxHeartbeats 2600000 in
/-- Specialize the finite central cover theorem to the KP Borel series and its
compact-finite inducing sections. -/
theorem kpCoverEisensteinInstance_of_cover (hBL : CoverEisensteinTheoremStatement.{u, u}) :
    KPCoverEisensteinInstanceStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ spl hs hcoeff hTor _ _ hOpen hπ ε haar _ hhaar
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ spl hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ spl hs hcoeff hTor
  let hpowers (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x :=
    WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ spl hs hcoeff hTor
  let := D.adelicTopology
  let hG := isConnectedReductive_generalLinear K (Fin r)
  let hsm := hG.smoothDimension_spec
  let hca := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hsm
  obtain ⟨N, rho₀, hN₀, hrho₀⟩ := kpBorel_positive_closed_representation (K := K) (r := r)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N' d rho hN hrho hsmooth hcalc ω l hω hl f hf hfK
    exact kpBorel_eisensteinContinuation_of_cover D c σ hOpen hπ hpowers rho hN hrho hsmooth hcalc
      hBL.1 hσ hω hl hf hfK
  · intro ω l hω hl s ω' hConj f hf hfK
    obtain ⟨k, ψ, coeff, Dc, hψ, hMer, R, hR⟩ :=
      kpBorel_intertwiningExpansion_of_cover D c σ hOpen hπ hpowers rho₀ hN₀ hrho₀ hsm hca
        hBL.2.1 hσ s hω hl hConj hf hfK haar hhaar
    refine ⟨k, ψ, coeff, Dc, fun i =>
      (mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ).mp (hψ i),
      fun i => (hMer i).2 r (LinearEquiv.refl ℂ (Fin r → ℂ)), R, ?_⟩
    intro ν hν F hF g t ht
    rw [hF.eq_flatBorelFamily]
    change borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ)
          haar s (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) g =
      borelHeightCharacter (kpWeylParameter s ν) t * ∑ i, coeff i ν * ψ i g
    rw [borelIntertwiningIntegral_eq_twist_kpStandardBorelIntertwiningOperator D σ hpowers s
        hOpen hπ hσ hf haar hhaar ν g ht, hR ν hν g]
  · intro ω l hω hl s ω' hConj f hf hfK EP DP hEPm hEPc
    have hω'Eq := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ s ω ω').mp hConj
    have hω' : IsKPEisensteinCharacter D c σ ε ω' := by
      rw [hω'Eq]
      exact IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω s
    have hl' : IsKPEisensteinExponent D c ω' (fun i => l (s⁻¹ i)) := by
      rw [hω'Eq]
      exact IsKPEisensteinExponent.weyl D c σ hσ hl s
    have hI := kpBorel_intertwiningExpansion_of_cover D c σ hOpen hπ hpowers rho₀ hN₀ hrho₀ hsm hca
      hBL.2.1 hσ s hω hl hConj hf hfK haar hhaar
    have hFE := kpBorel_compactTargetFunctionalEquation_of_cover D c σ hOpen hπ hpowers
      rho₀ hN₀ hrho₀ hsm hca hBL.2.2.1 hσ s hω hl hω' hl' hf hfK haar hhaar EP DP hEPm hEPc
    exact isKPBorelFunctionalEquationOn_of_archimedeanFinite D c σ s hOpen hπ hpowers hσ
      hω' hl' haar hhaar hf hI hFE
  · constructor
    · intro ω l hω hl s f hf hfK k ψ coeff Dc hcm hIc
      exact kpBorel_intertwiningRootHyperplanes_of_cover D c σ hOpen hπ hpowers
        rho₀ hN₀ hrho₀ hsm hca hBL.2.2.2.1 hσ s hω hl hf hfK haar hhaar ψ coeff Dc hcm hIc
    · intro ω l hω hl f hf hfK EP DP hEPm hEPc
      exact kpBorel_eisensteinRootHyperplanes_of_cover D c σ hOpen hπ hpowers
        rho₀ hN₀ hrho₀ hsm hca hBL.2.2.2.2 hσ hω hl hf hfK EP DP hEPm hEPc

/-- The finite central cover theorem implies its instance for the compact-finite
Kazhdan–Patterson Borel sections:
`CoverEisensteinTheoremStatement → KPCoverEisensteinInstanceStatement`. -/
def KPCoverEisensteinInstanceReductionStatement : Prop :=
  CoverEisensteinTheoremStatement.{u, u} → KPCoverEisensteinInstanceStatement.{u}

/-- `CoverEisensteinTheoremStatement` implies `KPCoverEisensteinInstanceStatement`. -/
theorem kpCoverEisensteinInstanceReduction :
    KPCoverEisensteinInstanceReductionStatement.{u} :=
  kpCoverEisensteinInstance_of_cover

end Langlands.KazhdanPatterson
