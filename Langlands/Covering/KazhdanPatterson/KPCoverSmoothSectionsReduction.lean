import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Covering.CentralCoverSmoothEisensteinStatements
import Langlands.Covering.KazhdanPatterson.KPCoverBorelContinuationDomains
import Langlands.Covering.KazhdanPatterson.KPCoverBorelContinuationTransport
import Langlands.Covering.KazhdanPatterson.KPCoverBorelRootHyperplanes
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSmoothSections
import Langlands.Covering.KazhdanPatterson.KPCoverBorelTorusWeyl
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.KazhdanPatterson.KPCoverSmoothTorus
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusMaximalAbelianProof

/-! # Smooth Bernstein–Lapid continuation for KP Borel sections

The main result is `kpCoverSmoothSections_of_torus`: the compact-finite instance
`KPCoverEisensteinInstanceStatement` and the split torus parts of the smooth theorem at the
Kazhdan–Patterson cover, `KPCoverSmoothTorusStatement`, imply `KPCoverSmoothSectionsStatement`.
The implication is recorded as `KPCoverSmoothSectionsTorusReductionStatement`. Its consequence
`kpCoverSmoothSections_of_cover` takes the smooth theorem on all finite central coverings,
`CoverSmoothEisensteinTheoremStatement`, instead; that implication is recorded as
`KPCoverSmoothSectionsReductionStatement`. -/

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
local notation "e" => kpBorelParameterEquiv K r
local notation "regular" => (Rpr).IsRegularParameter hA hT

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
local notation "H" => kpRationalPowerCenterSubgroup D c σ
local notation "Ω" => kpPowerCenterPreimage D c
local notation "F₀" => kpEisensteinSections D c σ hOpen hπ hpowers
local notation "Eis" => eisensteinSeries hK π σ₀

set_option maxHeartbeats 1400000 in
omit [Finite A] [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem kpBorel_inducingCharacter
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    {ε : A →* ℂˣ} (hε : Function.Injective ε)
    {ω : Ω →* ℂˣ} (hω : IsKPEisensteinCharacter D c σ ε ω)
    {χ : H →* ℂˣ} (hχ : IsKPRationalExtension D c σ ω χ)
    (hχc : letI := D.adelicTopology; Continuous χ) :
    letI := D.adelicTopology
    IsCoverTorusInducingCharacter π pStd lStd σ₀ H χ := by
  let := D.adelicTopology
  refine ⟨isSplitTorus_kpBorelLevi (K := K) (r := r), ?_,
    ker_kpCoverProjection_le_kpRationalPowerCenterSubgroup D c σ, ?_, hχc, ?_,
    kpRationalExtension_injOn_ker D c σ hε hω hχ⟩
  · rw [kpBorelLeviPreimage_eq_kpAdelicTorusPreimage D]
    exact hmax
  · rw [kpBorelRationalLeviLift_eq_diagonal_range D σ]
    exact le_sup_left
  · intro x hx
    rw [kpBorelRationalLeviLift_eq_diagonal_range D σ] at hx
    obtain ⟨t, ht⟩ := hx
    exact hχ.2 t x ht.symm

set_option maxHeartbeats 1500000 in
omit [Finite A] in
private theorem kpBorel_eisensteinContinuation_to_cover
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {ω : Ω →* ℂˣ} {f : E → ℂ} (hf : f ∈ F₀ hσ ω)
    (EP : (Fin r → ℂ) → E → ℂ) (DP : Set (Fin r → ℂ))
    (hEPm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP)
    (hEPc : IsKPEisensteinContinuation p (kpEisensteinSeries D σ) f EP) :
    IsCoverMeromorphicContinuationOn regular (Eis f) (fun lam => EP ((e).symm lam)) (e '' DP) := by
  refine ⟨fun g => (isMeromorphicInCoordinatesOn_kpBorelParameterEquiv_symm_iff
    (K := K) (fun ν => EP ν g) DP).mpr (hEPm g), ?_⟩
  exact (isKPEisensteinContinuation_iff_character D c σ hOpen hπ hpowers hσ hf
    (fun lam => EP ((e).symm lam))).mp (by simpa only [LinearEquiv.symm_apply_apply] using hEPc)

section Series

variable {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

set_option maxHeartbeats 2200000 in
omit [Finite A] in
private theorem kpBorel_smoothSeries_of_torus
    (hBL : letI := D.adelicTopology; letI := D.adelic_isTopologicalGroup hOpen
      CoverSmoothEisensteinSeriesTorusFor K G E π σ₀)
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    {ε : A →* ℂˣ} (hε : Function.Injective ε)
    {ω : Ω →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {χ : H →* ℂˣ} (hχ : IsKPRationalExtension D c σ ω χ)
    (hχc : letI := D.adelicTopology; Continuous χ) :
    letI := D.adelicTopology
    CoverSmoothEisensteinMeromorphicContinuationFor hsmooth hcalc rho hN hrho π σ₀ hK regular
        (F₀ hσ ω : Set (E → ℂ)) ∧
      CoverSmoothRootHyperplaneSingularitiesFor Rpr hA hT (F₀ hσ ω : Set (E → ℂ)) Eis := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have h := hBL P M U A₀ pStd uStd lStd aStd Rpr hA hT (fam).connectedReductive
    ((fam).isUnipotentRadical b) j₀
    (isUnipotentLift_kpStandardBorelUnipotentLift D hpowers hOpen hπ σ hσ)
    Kstd hK rho hN hrho hsmooth hcalc
    (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact K r) H χ
      (kpBorel_inducingCharacter D c σ hmax hε hω hχ hχc)
  have hS : coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ = (F₀ hσ ω : Set (E → ℂ)) :=
    kpStandardBorelTorusSections_eq D c σ hOpen hπ hpowers rho hsmooth hcalc hσ hN hrho
      hmax hω hl hχ
  change CoverSmoothEisensteinMeromorphicContinuationFor hsmooth hcalc rho hN hrho π σ₀ hK
      regular (coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ) ∧
    CoverSmoothRootHyperplaneSingularitiesFor Rpr hA hT
      (coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ) Eis at h
  simpa only [hS] using h

end Series

set_option maxHeartbeats 2200000 in
omit [Finite A] in
private theorem kpBorel_smoothEisenstein_family_of_torus
    (hBL : letI := D.adelicTopology; letI := D.adelic_isTopologicalGroup hOpen
      CoverSmoothEisensteinSeriesTorusFor K G E π σ₀)
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    {ε : A →* ℂˣ} (hε : Function.Injective ε)
    {ω : Ω →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {χ : H →* ℂˣ} (hχ : IsKPRationalExtension D c σ ω χ)
    (hχc : letI := D.adelicTopology; Continuous χ) :
    letI := D.adelicTopology
    ∃ (E' : (E → ℂ) → (Fin r → ℂ) → E → ℂ) (Dom : Set (Fin r → ℂ)),
      ∀ f ∈ F₀ hσ ω,
      IsKPEisensteinContinuation p (kpEisensteinSeries D σ) f (E' f) ∧
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => E' f ν g) Dom) ∧
      ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
        (hrho : IsClosedSubgroup rho) (hsmooth : SmoothOfRelativeDimension d (G).X.hom)
        (hcalc : AdelicDifferentialCommutator K G hsmooth),
        IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc π σ₀ (E' f)
          (IsKPSmoothAutomorphicValue rho hsmooth hcalc π) := by
  let := D.adelicTopology
  let hs := (fam).connectedReductive.smoothDimension_spec
  let hc := adelicDifferentialCommutator_of_smooth K G hs
  obtain ⟨N₀, rho₀, hN₀, hrho₀⟩ := kpBorel_positive_closed_representation (K := K) (r := r)
  obtain ⟨E₀, D₀, hE₀⟩ :=
    (kpBorel_smoothSeries_of_torus D c σ hOpen hπ hpowers rho₀ hN₀ hrho₀ hs hc
      hBL hσ hmax hε hω hl hχ hχc).1
  refine ⟨fun f ν => E₀ f (e ν), e ⁻¹' D₀, fun f hf => ?_⟩
  have hE₀c := (isKPEisensteinContinuation_iff_character D c σ hOpen hπ hpowers hσ hf _).mpr
    (hE₀ f hf).1.2
  have hE₀m g := ((hE₀ f hf).1.1 g).2 r e
  refine ⟨hE₀c, hE₀m, fun rho hN hrho hsmooth hcalc => ?_⟩
  obtain ⟨Eρ, Dρ, hEρ⟩ :=
    (kpBorel_smoothSeries_of_torus D c σ hOpen hπ hpowers rho hN hrho hsmooth hcalc
      hBL hσ hmax hε hω hl hχ hχc).1
  have hEρc := (isKPEisensteinContinuation_iff_character D c σ hOpen hπ hpowers hσ hf _).mpr
    (hEρ f hf).1.2
  have hEρm g := ((hEρ f hf).1.1 g).2 r e
  have hFr : IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc π σ₀ (fun ν => Eρ f (e ν))
      (IsKPSmoothAutomorphicValue rho hsmooth hcalc π) := by
    intro ν₀
    obtain ⟨W, hν₀, R, L, hL, F', hm, he⟩ := (hEρ f hf).2.2 r e ν₀
    exact ⟨W, hν₀, R, L, hL, F', _, hm,
      fun s hs' => ⟨he s hs', ((hEρ f hf).2.1 (e s.val) hs').2⟩⟩
  exact IsKPFrechetMeromorphic.congrOn rho hN hrho hsmooth hcalc π σ₀ hFr
    ((hEρm 1).1.inter (hE₀m 1).1)
    ((hEρm 1).2.1.inter_of_isOpen_left (hE₀m 1).2.1 (hEρm 1).1)
    (hEρc.eqOn hE₀c hEρm hE₀m)

private theorem kpBorel_rootHyperplanes_from_cover
    {Y : Type w} {S : Set (Y → ℂ)} {original : (Y → ℂ) → ComplexCharacterParameter K P → Y → ℂ}
    (hRoot : CoverSmoothRootHyperplaneSingularitiesFor Rpr hA hT S original)
    {f : Y → ℂ} (hf : f ∈ S) (Φ : (Fin r → ℂ) → Y → ℂ) (Dom : Set (Fin r → ℂ))
    (hΦ : IsCoverMeromorphicContinuationOn regular (original f)
      (fun lam => Φ ((e).symm lam)) (e '' Dom)) :
    IsKPRootHyperplaneBounded Φ Dom := by
  have h : IsKPBorelCharacterRootHyperplaneBounded K r (fun lam => Φ ((e).symm lam)) (e '' Dom) :=
    hRoot f hf _ _ hΦ r e
  simpa only [LinearEquiv.symm_apply_apply, Set.preimage_image_eq _ (e).injective] using
    isKPRootHyperplaneBounded_of_character K r h

local notation "op" => fun (s : Equiv.Perm (Fin r)) =>
  intertwiningOperator hK hK π σ₀ uStd lStd uStd j₀ (kpBorelLeviWeylMap K r s)
    (kpBorelLeviProjection K r) (permPoint (CommRingCat.of K) s)
local notation "I" => fun (s : Equiv.Perm (Fin r)) (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (haar : Measure (Adeles K)) =>
  borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) haar s
local notation "Weyl" => fun (s : Equiv.Perm (Fin r)) =>
  weylParameter lStd (kpBorelLeviWeylMap K r s) (kpBorelLeviProjection K r)

set_option maxHeartbeats 1700000 in
omit [Finite A] in
private theorem kpBorel_intertwiningContinuation_iff_cover
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (s : Equiv.Perm (Fin r)) {ω : Ω →* ℂˣ} {f : E → ℂ} (hf : f ∈ F₀ hσ ω)
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar)
    (M' : ComplexCharacterParameter K P → E → ℂ) :
    letI := D.adelicTopology
    IsKPIntertwiningContinuation p (I s hσ haar) s f (fun ν => M' (e ν)) ↔
      ∃ R : ℝ, ∀ lam, regular R lam → M' lam = op s f lam := by
  let := D.adelicTopology
  rw [isKPIntertwiningContinuation_iff_character D c σ hOpen hπ hpowers hσ s hf haar hhaar]
  have hop (lam : ComplexCharacterParameter K P) :
      kpStandardBorelIntertwiningOperator D σ hpowers s f ((e).symm lam) = op s f lam := by
    obtain ⟨ν, rfl⟩ := (e).surjective lam
    rw [LinearEquiv.symm_apply_apply, kpBorelParameterEquiv_apply]
    rfl
  simp only [hop]

set_option maxHeartbeats 1800000 in
omit [Finite A] in
private theorem kpBorel_intertwiningContinuation_to_cover
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (s : Equiv.Perm (Fin r)) {ω : Ω →* ℂˣ} {f : E → ℂ} (hf : f ∈ F₀ hσ ω)
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar)
    (M' : (Fin r → ℂ) → E → ℂ) (DM : Set (Fin r → ℂ))
    (hMm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) DM)
    (hMc : letI := D.adelicTopology; IsKPIntertwiningContinuation p (I s hσ haar) s f M') :
    letI := D.adelicTopology
    IsCoverMeromorphicContinuationOn regular (op s f) (fun lam => M' ((e).symm lam)) (e '' DM) := by
  let := D.adelicTopology
  refine ⟨fun g => (isMeromorphicInCoordinatesOn_kpBorelParameterEquiv_symm_iff
    (K := K) (fun ν => M' ν g) DM).mpr (hMm g), ?_⟩
  exact (kpBorel_intertwiningContinuation_iff_cover D c σ hOpen hπ hpowers hσ s hf
    haar hhaar (fun lam => M' ((e).symm lam))).mp
      (by simpa only [LinearEquiv.symm_apply_apply] using hMc)

section Intertwining

variable {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

set_option maxHeartbeats 2400000 in
include rho hN hrho hsmooth hcalc in
omit [Finite A] in
private theorem kpBorel_smoothIntertwining_of_torus
    (hBL : letI := D.adelicTopology; letI := D.adelic_isTopologicalGroup hOpen
      CoverSmoothIntertwiningTorusFor K G E π σ₀)
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    {ε : A →* ℂˣ} (hε : Function.Injective ε)
    {ω : Ω →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {χ : H →* ℂˣ} (hχ : IsKPRationalExtension D c σ ω χ)
    (hχc : letI := D.adelicTopology; Continuous χ)
    (s : Equiv.Perm (Fin r)) {ω' : Ω →* ℂˣ}
    (hConj : IsConjugateCharacter (σ (permGL K s)) ω ω') :
    letI := D.adelicTopology
    CoverSmoothIntertwiningMeromorphicContinuationFor (F₀ hσ ω : Set (E → ℂ))
      (F₀ hσ ω' : Set (E → ℂ)) regular (op s) ∧
      CoverSmoothEisensteinFunctionalEquationFor (F₀ hσ ω : Set (E → ℂ))
        (F₀ hσ ω' : Set (E → ℂ)) regular regular Eis (op s) Eis (Weyl s) ∧
      CoverSmoothRootHyperplaneSingularitiesFor Rpr hA hT (F₀ hσ ω : Set (E → ℂ)) (op s) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let χ' := kpRationalPowerCenterWeylCharacter D c σ s hσ χ
  let wPoint := permPoint (CommRingCat.of K) s
  have hω'Eq := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ s ω ω').mp hConj
  have hω' : IsKPEisensteinCharacter D c σ ε ω' := by
    rw [hω'Eq]
    exact IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω s
  have hl' : IsKPEisensteinExponent D c ω' (fun i => l (s⁻¹ i)) := by
    rw [hω'Eq]
    exact IsKPEisensteinExponent.weyl D c σ hσ hl s
  have hχ' : IsKPRationalExtension D c σ ω' χ' :=
    IsKPRationalExtension.weyl D c σ s hσ hχ hConj
  have hχ'c : Continuous χ' := continuous_kpRationalPowerCenterWeylCharacter D c σ s hOpen hσ hχc
  have hx : σ₀ (rationalInnerPoint K G wPoint) = σ (permGL K s) :=
    congrArg σ (rationalSubgroupEquiv_rationalInnerPoint_permPoint K r s)
  have hχConj := isConjugateCharacter_kpRationalPowerCenterWeylCharacter D c σ s hσ χ
  have hH : H = (H).map (MulAut.conj (σ₀ (rationalInnerPoint K G wPoint))).toMonoidHom := by
    rw [hx]
    exact (Subgroup.mem_normalizer_iff_map_conj_eq.mp hχConj.choose).symm
  have hCov (t t' : H)
      (ht : (t' : E) = σ₀ (rationalInnerPoint K G wPoint) * t *
        (σ₀ (rationalInnerPoint K G wPoint))⁻¹) : χ' t' = χ t := by
    apply hχConj.apply_eq
    rw [hx] at ht
    rw [ht]
    group
  have hj := isUnipotentLift_kpStandardBorelUnipotentLift D hpowers hOpen hπ σ hσ
  have h := hBL P M U P M U A₀ A₀ pStd uStd lStd aStd Rpr hA hT
    pStd uStd lStd aStd Rpr hA hT (kpBorelLeviProjection K r) wPoint (kpBorelLeviWeylMap K r s)
    (fam).connectedReductive ((fam).isUnipotentRadical b) ((fam).isUnipotentRadical b)
    ((fam).isIso_subgroupMultiplication_levi_radical b) (levi_comp_kpBorelLeviProjection K r)
    (isWeylConjugation_kpBorelLeviWeylMap K r s) j₀ j₀ hj hj Kstd hK hK rho hsmooth hcalc
    (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact K r) hrho H H χ χ'
      (kpBorel_inducingCharacter D c σ hmax hε hω hχ hχc)
      (kpBorel_inducingCharacter D c σ hmax hε hω' hχ' hχ'c) hH hCov
  let S := coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ
  let S' := coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ'
  change CoverSmoothIntertwiningMeromorphicContinuationFor S S' regular (op s) ∧
    CoverSmoothEisensteinFunctionalEquationFor S S' regular regular Eis (op s) Eis (Weyl s) ∧
    CoverSmoothRootHyperplaneSingularitiesFor Rpr hA hT S (op s) at h
  have hS : S = (F₀ hσ ω : Set (E → ℂ)) :=
    kpStandardBorelTorusSections_eq D c σ hOpen hπ hpowers rho hsmooth hcalc hσ hN hrho
      hmax hω hl hχ
  have hS' : S' = (F₀ hσ ω' : Set (E → ℂ)) :=
    kpStandardBorelTorusSections_eq D c σ hOpen hπ hpowers rho hsmooth hcalc hσ hN hrho
      hmax hω' hl' hχ'
  simpa only [hS, hS'] using h

end Intertwining

set_option maxHeartbeats 2200000 in
omit [Finite A] in
private theorem kpBorel_smoothFunctionalEquation_from_cover
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (s : Equiv.Perm (Fin r)) {ω ω' : Ω →* ℂˣ}
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar)
    (hFE : letI := D.adelicTopology
      CoverSmoothEisensteinFunctionalEquationFor (F₀ hσ ω : Set (E → ℂ)) (F₀ hσ ω' : Set (E → ℂ))
        regular regular Eis (op s) Eis (Weyl s))
    {f : E → ℂ} (hf : f ∈ F₀ hσ ω)
    (EP : (Fin r → ℂ) → E → ℂ) (DP : Set (Fin r → ℂ))
    (hEPm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP)
    (hEPc : IsKPEisensteinContinuation p (kpEisensteinSeries D σ) f EP)
    (M' : (Fin r → ℂ) → E → ℂ) (DM : Set (Fin r → ℂ))
    (hMm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) DM)
    (hMs : ∀ ν ∈ DM, M' ν ∈ F₀ hσ ω')
    (hMc : letI := D.adelicTopology; IsKPIntertwiningContinuation p (I s hσ haar) s f M')
    (EQ : (E → ℂ) → (Fin r → ℂ) → E → ℂ) (DQ : Set (Fin r → ℂ))
    (hEQm : ∀ h ∈ F₀ hσ ω', ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EQ h ν g) DQ)
    (hEQc : ∀ h ∈ F₀ hσ ω', IsKPEisensteinContinuation p (kpEisensteinSeries D σ) h (EQ h))
    (ν : Fin r → ℂ) (hν : ν ∈ DP ∩ DM) (hwν : kpWeylParameter s ν ∈ DQ) :
    EP ν = EQ (M' ν) (kpWeylParameter s ν) := by
  let := D.adelicTopology
  have hEP : EP ν ∈ coverMeromorphicContinuationValues {f} regular Eis f (e ν) := by
    refine ⟨fun _ lam => EP ((e).symm lam), e '' DP, ?_, ⟨ν, hν.1, rfl⟩,
      by simp only [LinearEquiv.symm_apply_apply]⟩
    intro ψ hψ
    rw [Set.mem_singleton_iff.mp hψ]
    exact kpBorel_eisensteinContinuation_to_cover D c σ hOpen hπ hpowers hσ hf EP DP hEPm hEPc
  have hM : M' ν ∈ coverMeromorphicContinuationValues {f} regular (op s) f (e ν) ∩
      (F₀ hσ ω' : Set (E → ℂ)) := by
    refine ⟨⟨fun _ lam => M' ((e).symm lam), e '' DM, ?_, ⟨ν, hν.2, rfl⟩,
      by simp only [LinearEquiv.symm_apply_apply]⟩, hMs ν hν.2⟩
    intro ψ hψ
    rw [Set.mem_singleton_iff.mp hψ]
    exact kpBorel_intertwiningContinuation_to_cover D c σ hOpen hπ hpowers hσ s hf
      haar hhaar M' DM hMm hMc
  have hw : Weyl s (e ν) = e (kpWeylParameter s ν) := by
    simp only [kpBorelParameterEquiv_apply, weylParameter_kpBorelParameter]
  have hEQ : EQ (M' ν) (kpWeylParameter s ν) ∈
      coverMeromorphicContinuationValues (F₀ hσ ω' : Set (E → ℂ)) regular Eis (M' ν) (Weyl s (e ν)) := by
    refine ⟨fun ψ lam => EQ ψ ((e).symm lam), e '' DQ, ?_,
      ⟨kpWeylParameter s ν, hwν, hw.symm⟩, by simp only [hw, LinearEquiv.symm_apply_apply]⟩
    intro ψ hψ
    exact kpBorel_eisensteinContinuation_to_cover D c σ hOpen hπ hpowers hσ hψ (EQ ψ) DQ
      (hEQm ψ hψ) (hEQc ψ hψ)
  exact hFE f hf (e ν) _ hEP _ hM _ hEQ

set_option maxHeartbeats 3200000 in
/-- The compact-finite KP instance and the split torus parts of the smooth Bernstein–Lapid
theorem at the Kazhdan–Patterson cover give the instance for all KP Borel sections. -/
theorem kpCoverSmoothSections_of_torus (hFinite : KPCoverEisensteinInstanceStatement.{u})
    (hTorus : KPCoverSmoothTorusStatement.{u}) :
    KPCoverSmoothSectionsStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ spl hs hcoeff hTor _ _ hOpen hπ ε haar hε hhaar
  classical
  have hBL := hTorus K n hζ r c hc ρ J hJ spl hs hcoeff hTor hOpen hπ
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ spl hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ spl hs hcoeff hTor
  let hpowers (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x :=
    WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ spl hs hcoeff hTor
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let E₀ := D.cocycle.Extension
  let H₀ := kpRationalPowerCenterSubgroup D c σ
  let Ω₀ := kpPowerCenterPreimage D c
  let F₀' := kpEisensteinSections D c σ hOpen hπ hpowers hσ
  let π₁ := kpCoverProjection D
  let σ₁ := kpCoverRationalLift D σ
  let e₀ := kpBorelParameterEquiv K r
  have hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H₀ : Set E₀) = H₀ :=
    kpAdelicTorusMaximalAbelian.2 K n hζ r c hc ρ J hJ spl hs hcoeff hTor
  have hext {ω : Ω₀ →* ℂˣ} (hω : IsKPEisensteinCharacter D c σ ε ω)
      {f : E₀ → ℂ} (hf : f ∈ F₀' ω) (hn : f ≠ 0) :
      ∃ χ : H₀ →* ℂˣ, IsKPRationalExtension D c σ ω χ ∧ Continuous χ := by
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hn
    obtain ⟨χ, hχ⟩ := exists_kpRationalExtension_of_selfCentralizing D c σ hmax ω hω.2.2
    exact ⟨χ, hχ, continuous_kpRationalExtension_of_section D c σ hOpen hπ hpowers hσ hmax hχ hf hg⟩
  let hsm := (isConnectedReductive_generalLinear K (Fin r)).smoothDimension_spec
  let hca := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hsm
  obtain ⟨N₀, rho₀, hN₀, hrho₀⟩ := kpBorel_positive_closed_representation (K := K) (r := r)
  have hEzero := isKPEisensteinContinuation_zero D σ
  have hIzero (s : Equiv.Perm (Fin r)) :=
    isKPIntertwiningContinuation_zero (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) haar s
  have hMerZero (_ : E₀) :
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun _ : Fin r → ℂ => (0 : ℂ)) Set.univ :=
    isMeromorphicOn_const 0
  have hFiniteRoots := (hFinite K n hζ r c hc ρ J hJ spl hs hcoeff hTor hOpen hπ
    ε haar hε hhaar).2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω l hω hl
    by_cases h : ∃ f ∈ F₀' ω, f ≠ 0
    · obtain ⟨f, hf, hn⟩ := h
      obtain ⟨χ, hχ, hχc⟩ := hext hω hf hn
      exact kpBorel_smoothEisenstein_family_of_torus D c σ hOpen hπ hpowers
        hBL.1 hσ hmax hε hω hl hχ hχc
    · refine ⟨fun _ _ => 0, Set.univ, fun f hf => ?_⟩
      have hf₀ : f = 0 := by by_contra hn; exact h ⟨f, hf, hn⟩
      subst f
      refine ⟨hEzero, hMerZero, fun rho hN hrho hsmooth hcalc => ?_⟩
      apply isKPFrechetMeromorphic_zero rho hN hrho hsmooth hcalc π₁ σ₁
      simpa only [π₁, generalLinearMatrixProjection_kpCoverProjection] using
        kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ
  · intro ω l hω hl s ω' hConj
    by_cases h : ∃ f ∈ F₀' ω, f ≠ 0
    · obtain ⟨f, hf, hn⟩ := h
      obtain ⟨χ, hχ, hχc⟩ := hext hω hf hn
      obtain ⟨M', Dom, hM⟩ :=
        (kpBorel_smoothIntertwining_of_torus D c σ hOpen hπ hpowers rho₀ hN₀ hrho₀ hsm hca
          hBL.2 hσ hmax hε hω hl hχ hχc s hConj).1
      exact ⟨fun ψ ν => M' ψ (e₀ ν), e₀ ⁻¹' Dom, fun ψ hψ =>
        ⟨fun g => ((hM ψ hψ).1.1 g).2 r e₀, fun ν hν => (hM ψ hψ).2 (e₀ ν) hν,
          (kpBorel_intertwiningContinuation_iff_cover D c σ hOpen hπ hpowers hσ s hψ haar hhaar
            (M' ψ)).mpr (hM ψ hψ).1.2⟩⟩
    · refine ⟨fun _ _ => 0, Set.univ, fun f hf => ?_⟩
      have hf₀ : f = 0 := by by_contra hn; exact h ⟨f, hf, hn⟩
      subst f
      exact ⟨hMerZero, fun _ _ => (F₀' ω').zero_mem, hIzero s⟩
  · intro ω l hω hl s ω' hConj f hf EP DP hEPm hEPc M' DM hMm hMs hMc EQ DQ hEQm hEQc ν hν hwν
    by_cases hn : f = 0
    · subst f
      have hE := hEPc.eqOn hEzero hEPm hMerZero
      have hM := hMc.eqOn (hIzero s) hMm hMerZero
      have hQ := (hEQc 0 (F₀' ω').zero_mem).eqOn hEzero
        (hEQm 0 (F₀' ω').zero_mem) hMerZero
      rw [hE ⟨hν.1, Set.mem_univ _⟩, hM ⟨hν.2, Set.mem_univ _⟩,
        hQ ⟨hwν, Set.mem_univ _⟩]
    · obtain ⟨χ, hχ, hχc⟩ := hext hω hf hn
      have hFE := (kpBorel_smoothIntertwining_of_torus D c σ hOpen hπ hpowers
        rho₀ hN₀ hrho₀ hsm hca hBL.2 hσ hmax hε hω hl hχ hχc s hConj).2.1
      exact kpBorel_smoothFunctionalEquation_from_cover D c σ hOpen hπ hpowers hσ s haar hhaar
        hFE hf EP DP hEPm hEPc M' DM hMm hMs hMc EQ DQ hEQm hEQc ν hν hwν
  · constructor
    · intro ω l hω hl s f hf M' DM hMm hMc
      by_cases hn : f = 0
      · subst f
        have hM := hMc.eqOn (hIzero s) hMm hMerZero
        exact isKPRootHyperplaneBounded_of_eqOn_zero (fun _ hν => hM ⟨hν, Set.mem_univ _⟩)
      · obtain ⟨χ, hχ, hχc⟩ := hext hω hf hn
        let ω' := kpEisensteinWeylCharacter D c σ hσ s ω
        have hConj := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ s ω ω').mpr rfl
        have hRoot := (kpBorel_smoothIntertwining_of_torus D c σ hOpen hπ hpowers
          rho₀ hN₀ hrho₀ hsm hca hBL.2 hσ hmax hε hω hl hχ hχc s hConj).2.2
        exact kpBorel_rootHyperplanes_from_cover hRoot hf M' DM
          (kpBorel_intertwiningContinuation_to_cover D c σ hOpen hπ hpowers hσ s hf
            haar hhaar M' DM hMm hMc)
    · intro ω l hω hl f hf EP DP hEPm hEPc
      by_cases hfK : IsInfiniteSubgroupFinite π₁ (kpArchimedeanCompact K r) f
      · exact hFiniteRoots ω l hω hl f hf hfK EP DP hEPm hEPc
      by_cases hn : f = 0
      · subst f
        have hE := hEPc.eqOn hEzero hEPm hMerZero
        exact isKPRootHyperplaneBounded_of_eqOn_zero (fun _ hν => hE ⟨hν, Set.mem_univ _⟩)
      · obtain ⟨χ, hχ, hχc⟩ := hext hω hf hn
        have hRoot := (kpBorel_smoothSeries_of_torus D c σ hOpen hπ hpowers rho₀ hN₀ hrho₀ hsm hca
          hBL.1 hσ hmax hε hω hl hχ hχc).2
        exact kpBorel_rootHyperplanes_from_cover hRoot hf EP DP
          (kpBorel_eisensteinContinuation_to_cover D c σ hOpen hπ hpowers hσ hf EP DP hEPm hEPc)

/-- The compact-finite KP instance and the smooth Bernstein–Lapid theorem on finite central
coverings give the instance for all KP Borel sections. -/
theorem kpCoverSmoothSections_of_cover (hFinite : KPCoverEisensteinInstanceStatement.{u})
    (hBL : CoverSmoothEisensteinTheoremStatement.{u, u}) :
    KPCoverSmoothSectionsStatement.{u} :=
  kpCoverSmoothSections_of_torus hFinite (kpCoverSmoothTorus_of_cover hBL)

/-- The compact-finite Kazhdan–Patterson instance and the split torus parts of the smooth
Bernstein–Lapid theorem at the Kazhdan–Patterson cover imply the instance for all
Kazhdan–Patterson Borel sections:
`KPCoverEisensteinInstanceStatement → KPCoverSmoothTorusStatement →
KPCoverSmoothSectionsStatement`. -/
def KPCoverSmoothSectionsTorusReductionStatement : Prop :=
  KPCoverEisensteinInstanceStatement.{u} → KPCoverSmoothTorusStatement.{u} →
    KPCoverSmoothSectionsStatement.{u}

/-- `KPCoverEisensteinInstanceStatement` and `KPCoverSmoothTorusStatement` imply
`KPCoverSmoothSectionsStatement`. -/
theorem kpCoverSmoothSectionsTorusReduction : KPCoverSmoothSectionsTorusReductionStatement.{u} :=
  kpCoverSmoothSections_of_torus

/-- The compact-finite Kazhdan–Patterson instance and the smooth Bernstein–Lapid theorem on
finite central coverings imply the instance for all Kazhdan–Patterson Borel sections:
`KPCoverEisensteinInstanceStatement → CoverSmoothEisensteinTheoremStatement →
KPCoverSmoothSectionsStatement`. -/
def KPCoverSmoothSectionsReductionStatement : Prop :=
  KPCoverEisensteinInstanceStatement.{u} → CoverSmoothEisensteinTheoremStatement.{u, u} →
    KPCoverSmoothSectionsStatement.{u}

/-- `KPCoverEisensteinInstanceStatement` and `CoverSmoothEisensteinTheoremStatement` imply
`KPCoverSmoothSectionsStatement`. -/
theorem kpCoverSmoothSectionsReduction : KPCoverSmoothSectionsReductionStatement.{u} :=
  kpCoverSmoothSections_of_cover

end Langlands.KazhdanPatterson
