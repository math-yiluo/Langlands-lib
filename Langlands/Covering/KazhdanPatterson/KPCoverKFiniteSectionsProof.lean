import Langlands.Covering.KazhdanPatterson.KPCoverKFiniteSections
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstanceProof
import Langlands.Covering.KazhdanPatterson.KPCoverTorusIntertwiningSingularitiesProof
import Langlands.Covering.KazhdanPatterson.KPCoverTorusCommonDomain
import Langlands.Covering.CentralCoverTorusConstantTermCriterionProof
import Langlands.Covering.CentralCoverTorusFunctionalEquation

/-! # Common meromorphy domains on the compact-finite KP Borel model -/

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

section Expansion

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E]
  {p : E →* AdelicGL K r} {f : E → ℂ} {I : (E → ℂ) → E → ℂ} {s : Equiv.Perm (Fin r)}
  {M : (Fin r → ℂ) → E → ℂ} {D : Set (Fin r → ℂ)} {S : Set (E → ℂ)}

/-- Recover coefficients on the entire domain of the given continuation by evaluating
in a basis of the span of the original finite expansion. -/
private theorem expansionOnDomain
    (hm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) D)
    (hc : IsKPIntertwiningContinuation p I s f M)
    {k : ℕ} {ψ : Fin k → E → ℂ} {a : Fin k → (Fin r → ℂ) → ℂ}
    (hψ : ∀ i, ψ i ∈ S)
    (ha : IsKPIntertwiningContinuation p I s f (fun ν g => ∑ i, a i ν * ψ i g)) :
    ∃ (m : ℕ) (u : Fin m → E → ℂ) (b : Fin m → (Fin r → ℂ) → ℂ),
      (∀ j, u j ∈ S) ∧ (∀ j, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (b j) D) ∧
      IsKPIntertwiningContinuation p I s f (fun ν g => ∑ j, b j ν * u j g) ∧
      ∀ ν ∈ D, ∀ g, M ν g = ∑ j, b j ν * u j g := by
  classical
  obtain ⟨R, hR⟩ := hc
  obtain ⟨R', hR'⟩ := ha
  have mono {R₁ R₂ : ℝ} {ν : Fin r → ℂ} (h : R₁ ≤ R₂) (hν : IsKPRegularParameter R₂ ν) :
      IsKPRegularParameter R₁ ν := fun i j hij => h.trans_lt (hν i j hij)
  have hspan (ν : Fin r → ℂ) (hν : IsKPRegularParameter (max R R') ν) :
      M ν ∈ Submodule.span ℂ (Set.range ψ) := by
    have he : M ν = ∑ i, a i ν • ψ i := by
      funext g
      obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
      have hF := isFlatBorelFamily_flatBorelFamily p f
      rw [Finset.sum_apply]
      apply mul_left_cancel₀ (a := borelHeightCharacter (kpWeylParameter s ν) t)
      · rw [borelHeightCharacter_eq_exp_sum]
        exact Complex.exp_ne_zero _
      exact (hR ν (mono (le_max_left _ _) hν) _ hF g t ht).symm.trans
        (hR' ν (mono (le_max_right _ _) hν) _ hF g t ht)
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let id₀ := LinearEquiv.refl ℂ (Fin r → ℂ)
  have hmg (g : E) : IsMeromorphicInCoordinatesOn (fun ν => M ν g) D :=
    isMeromorphicInCoordinatesOn_of_coordinates id₀ (hm g)
  have hcont : IsCoverMeromorphicContinuationOn IsKPRegularParameter M M D :=
    ⟨hmg, 0, fun _ _ => rfl⟩
  let := FiniteDimensional.span_of_finite ℂ (Set.finite_range ψ)
  obtain ⟨m, u, b, _, hu, hb, ⟨R₀, hreg⟩, heq⟩ :=
    exists_independent_expansion_of_continuation (regular := IsKPRegularParameter)
      (fun h hν => mono h hν)
      (fun t _ e => (isOpen_setOf_isKPRegularParameter t).preimage e.toContinuousLinearEquiv.continuous)
      (fun t _ e => by
        obtain ⟨ν, hν⟩ := nonempty_setOf_isKPRegularParameter r t
        exact ⟨e.symm ν, by simpa only [Set.mem_ofPred_eq, LinearEquiv.apply_symm_apply] using hν⟩)
      (hmg 1).isOpenDenseInCoordinates hcont (Set.range ψ) hspan
  refine ⟨m, u, b, fun j => ?_, fun j => (hb j).2 r id₀, ⟨max R R₀, ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := hu j
    exact hi ▸ hψ i
  · intro ν hν F hF g t ht
    rw [hR ν (mono (le_max_left _ _) hν) F hF g t ht, hreg ν (mono (le_max_right _ _) hν) g]
  · intro ν hν g
    rw [heq ν hν, Finset.sum_apply]
    rfl

/-- Center the coefficients at the point where the functional equation is needed.
The new first section is the value of the continued intertwiner at that point. -/
private theorem evaluateExpansion
    (hm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) D)
    {ν : Fin r → ℂ} (hM : M ν ∈ S)
    {k : ℕ} {u : Fin k → E → ℂ} {b : Fin k → (Fin r → ℂ) → ℂ}
    (hu : ∀ i, u i ∈ S) (hb : ∀ i, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (b i) D)
    (hc : IsKPIntertwiningContinuation p I s f (fun z g => ∑ i, b i z * u i g))
    (he : ∀ g, M ν g = ∑ i, b i ν * u i g)
    (L : (E → ℂ) → E → ℂ) (v : E → ℂ)
    (hFE : ∀ (m : ℕ) (ψ : Fin m → E → ℂ) (a : Fin m → (Fin r → ℂ) → ℂ),
      (∀ j, ψ j ∈ S) → (∀ j, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (a j) D) →
      IsKPIntertwiningContinuation p I s f (fun z g => ∑ j, a j z * ψ j g) →
      ∀ g, v g = ∑ j, a j ν * L (ψ j) g) : v = L (M ν) := by
  let ψ : Fin (k + 1) → E → ℂ := Fin.cons (M ν) u
  let a : Fin (k + 1) → (Fin r → ℂ) → ℂ := Fin.cons (fun _ => 1) (fun i z => b i z - b i ν)
  have hψ : ∀ j, ψ j ∈ S := by
    intro j
    cases j using Fin.cases with
    | zero => exact hM
    | succ i => simpa only [ψ, Fin.cons_succ] using hu i
  have ha : ∀ j, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (a j) D := by
    have hconst (x : ℂ) : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun _ => x) D :=
      (isMeromorphicOn_const x).restrict_domain (hm 1).1 (hm 1).2.1 (Set.subset_univ _)
    intro j
    cases j using Fin.cases with
    | zero => exact hconst 1
    | succ i => simpa only [a, Fin.cons_succ, sub_eq_add_neg] using!
        (hb i).add_sameDomain (hconst (-b i ν))
  have hc' : IsKPIntertwiningContinuation p I s f (fun z g => ∑ j, a j z * ψ j g) := by
    convert hc using 1
    funext z g
    simp only [Fin.sum_univ_succ, a, ψ, Fin.cons_zero, Fin.cons_succ, one_mul, sub_mul,
      Finset.sum_sub_distrib, he g]
    ring
  funext g
  simpa only [Fin.sum_univ_succ, a, ψ, Fin.cons_zero, Fin.cons_succ, one_mul, sub_self,
    zero_mul, Finset.sum_const_zero, add_zero] using hFE (k + 1) ψ a hψ ha hc' g

end Expansion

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

local notation "SF" => fun hσ ω =>
  {f ∈ F₀ hσ ω | IsInfiniteSubgroupFinite π (kpArchimedeanCompact K r) f}

section Series

variable {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

set_option maxHeartbeats 2200000 in
omit [Finite A] in
private theorem kpBorel_compactFiniteSeries_of_torus
    (hBL : letI := D.adelicTopology; letI := D.adelic_isTopologicalGroup hOpen
      CoverTorusEisensteinCommonDomainStatementFor K G E π σ₀)
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    {ε : A →* ℂˣ} (hε : Function.Injective ε)
    {ω : Ω →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {χ : H →* ℂˣ} (hχ : IsKPRationalExtension D c σ ω χ)
    (hχc : letI := D.adelicTopology; Continuous χ) :
    letI := D.adelicTopology
    CoverSmoothEisensteinMeromorphicContinuationFor hsmooth hcalc rho hN hrho π σ₀ hK regular
      (SF hσ ω) := by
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
      regular (coverCompactFiniteTorusSections hsmooth hcalc rho π Γ hK H χ) at h
  simpa only [coverCompactFiniteTorusSections, hS, kpArchimedeanCompact_eq_comap_ofInfinite] using! h

end Series

set_option maxHeartbeats 2200000 in
omit [Finite A] in
private theorem kpBorel_compactFiniteEisenstein_family_of_torus
    (hBL : letI := D.adelicTopology; letI := D.adelic_isTopologicalGroup hOpen
      CoverTorusEisensteinCommonDomainStatementFor K G E π σ₀)
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    {ε : A →* ℂˣ} (hε : Function.Injective ε)
    {ω : Ω →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {χ : H →* ℂˣ} (hχ : IsKPRationalExtension D c σ ω χ)
    (hχc : letI := D.adelicTopology; Continuous χ) :
    letI := D.adelicTopology
    ∃ (E' : (E → ℂ) → (Fin r → ℂ) → E → ℂ) (Dom : Set (Fin r → ℂ)),
      ∀ f ∈ SF hσ ω,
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
    (kpBorel_compactFiniteSeries_of_torus D c σ hOpen hπ hpowers rho₀ hN₀ hrho₀ hs hc
      hBL hσ hmax hε hω hl hχ hχc)
  refine ⟨fun f ν => E₀ f (e ν), e ⁻¹' D₀, fun f hf => ?_⟩
  have hE₀c := (isKPEisensteinContinuation_iff_character D c σ hOpen hπ hpowers hσ hf.1 _).mpr
    (hE₀ f hf).1.2
  have hE₀m g := ((hE₀ f hf).1.1 g).2 r e
  refine ⟨hE₀c, hE₀m, fun rho hN hrho hsmooth hcalc => ?_⟩
  obtain ⟨Eρ, Dρ, hEρ⟩ :=
    (kpBorel_compactFiniteSeries_of_torus D c σ hOpen hπ hpowers rho hN hrho hsmooth hcalc
      hBL hσ hmax hε hω hl hχ hχc)
  have hEρc := (isKPEisensteinContinuation_iff_character D c σ hOpen hπ hpowers hσ hf.1 _).mpr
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

local notation "op" => fun (s : Equiv.Perm (Fin r)) =>
  intertwiningOperator hK hK π σ₀ uStd lStd uStd j₀ (kpBorelLeviWeylMap K r s)
    (kpBorelLeviProjection K r) (permPoint (CommRingCat.of K) s)
local notation "I" => fun (s : Equiv.Perm (Fin r)) (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (haar : Measure (Adeles K)) =>
  borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) haar s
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

section Intertwining

variable {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

set_option maxHeartbeats 2400000 in
include rho hN hrho hsmooth hcalc in
omit [Finite A] in
private theorem kpBorel_compactFiniteIntertwining_of_torus
    (hBL : letI := D.adelicTopology; letI := D.adelic_isTopologicalGroup hOpen
      CoverTorusIntertwiningCommonDomainStatementFor K G E π σ₀)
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
    CoverSmoothIntertwiningMeromorphicContinuationFor (SF hσ ω)
      (F₀ hσ ω' : Set (E → ℂ)) regular (op s) := by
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
  change CoverSmoothIntertwiningMeromorphicContinuationFor
    (coverCompactFiniteTorusSections hsmooth hcalc rho π Γ hK H χ) S' regular (op s) at h
  have hS : S = (F₀ hσ ω : Set (E → ℂ)) :=
    kpStandardBorelTorusSections_eq D c σ hOpen hπ hpowers rho hsmooth hcalc hσ hN hrho
      hmax hω hl hχ
  have hS' : S' = (F₀ hσ ω' : Set (E → ℂ)) :=
    kpStandardBorelTorusSections_eq D c σ hOpen hπ hpowers rho hsmooth hcalc hσ hN hrho
      hmax hω' hl' hχ'
  unfold S at hS
  simpa only [coverCompactFiniteTorusSections, hS, hS', kpArchimedeanCompact_eq_comap_ofInfinite]
    using! h

end Intertwining

set_option maxHeartbeats 6000000 in
private theorem kFiniteSections_of_commonDomain (hFinite : KPCoverEisensteinInstanceStatement.{u})
    (hTorus : KPCoverTorusCommonDomainStatement.{u}) : KPCoverKFiniteSectionsStatement.{u} := by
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
  obtain ⟨_, hInt, hFE, hRootsM, hRootsE⟩ := hFinite K n hζ r c hc ρ J hJ spl hs hcoeff hTor
    hOpen hπ ε haar hε hhaar
  let S₀ (ω : Ω₀ →* ℂˣ) := {f ∈ F₀' ω | IsInfiniteSubgroupFinite π₁ (kpArchimedeanCompact K r) f}
  let W := kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ
  have hW {ω : Ω₀ →* ℂˣ} {f : E₀ → ℂ} : f ∈ W ω ↔ f ∈ S₀ ω :=
    mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ
  let I₀ := borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) haar
  have expand (ω : Ω₀ →* ℂˣ) (l : Fin r → ℝ) (hω : IsKPEisensteinCharacter D c σ ε ω)
      (hl : IsKPEisensteinExponent D c ω l) (s : Equiv.Perm (Fin r)) (ω' : Ω₀ →* ℂˣ)
      (hConj : IsConjugateCharacter (σ (permGL K s)) ω ω') (f : E₀ → ℂ) (hf : f ∈ S₀ ω)
      (M' : (Fin r → ℂ) → E₀ → ℂ) (DM : Set (Fin r → ℂ))
      (hm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) DM)
      (hc' : IsKPIntertwiningContinuation (kpNumberFieldAdelicProjection D) (I₀ s) s f M') :
      ∃ (m : ℕ) (u : Fin m → E₀ → ℂ) (a : Fin m → (Fin r → ℂ) → ℂ),
        (∀ j, u j ∈ S₀ ω') ∧ (∀ j, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (a j) DM) ∧
        IsKPIntertwiningContinuation (kpNumberFieldAdelicProjection D) (I₀ s) s f
          (fun ν g => ∑ j, a j ν * u j g) ∧
        ∀ ν ∈ DM, ∀ g, M' ν g = ∑ j, a j ν * u j g := by
    obtain ⟨k, ψ, a, _, hψ, _, ha⟩ := hInt ω l hω hl s ω' hConj f hf.1 hf.2
    exact expansionOnDomain (S := S₀ ω') (ψ := ψ) (a := a) hm hc' hψ ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω l hω hl
    by_cases h : ∃ f ∈ F₀' ω, f ≠ 0
    · obtain ⟨f, hf, hn⟩ := h
      obtain ⟨χ, hχ, hχc⟩ := hext hω hf hn
      exact kpBorel_compactFiniteEisenstein_family_of_torus D c σ hOpen hπ hpowers
        hBL.1 hσ hmax hε hω hl hχ hχc
    · refine ⟨fun _ _ => 0, Set.univ, fun f hf => ?_⟩
      have hf₀ : f = 0 := by by_contra hn; exact h ⟨f, hf.1, hn⟩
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
        kpBorel_compactFiniteIntertwining_of_torus D c σ hOpen hπ hpowers rho₀ hN₀ hrho₀ hsm hca
          hBL.2 hσ hmax hε hω hl hχ hχc s hConj
      refine ⟨fun ψ ν => M' ψ (e₀ ν), e₀ ⁻¹' Dom, fun ψ hψ => ?_⟩
      have hm g := ((hM ψ hψ).1.1 g).2 r e₀
      have hc' := (kpBorel_intertwiningContinuation_iff_cover D c σ hOpen hπ hpowers hσ s hψ.1
        haar hhaar (M' ψ)).mpr (hM ψ hψ).1.2
      refine ⟨hm, ?_, hc'⟩
      obtain ⟨m, u, a, hu, _, _, he⟩ := expand ω l hω hl s ω' hConj ψ hψ
        (fun ν => M' ψ (e₀ ν)) (e₀ ⁻¹' Dom) hm hc'
      intro ν hν
      apply hW.mp
      have heq : M' ψ (e₀ ν) = ∑ j, a j ν • u j := by
        funext g
        rw [Finset.sum_apply]
        exact he ν hν g
      change M' ψ (e₀ ν) ∈ W ω'
      rw [heq]
      exact Submodule.sum_mem _ fun j _ => (W ω').smul_mem _ (hW.mpr (hu j))
    · refine ⟨fun _ _ => 0, Set.univ, fun f hf => ?_⟩
      have hf₀ : f = 0 := by by_contra hn; exact h ⟨f, hf.1, hn⟩
      subst f
      exact ⟨hMerZero, fun _ _ => hW.mp (W ω').zero_mem, hIzero s⟩
  · intro ω l hω hl s ω' hConj f hf EP DP hEPm hEPc M' DM hMm hMs hMc EQ DQ hEQm hEQc ν hν hwν
    obtain ⟨m, u, a, hu, ha, hc', he⟩ := expand ω l hω hl s ω' hConj f hf M' DM hMm hMc
    refine evaluateExpansion (S := S₀ ω') (u := u) («b» := a) hMm (hMs ν hν.2) hu ha hc'
      (he ν hν.2) (fun ψ => EQ ψ (kpWeylParameter s ν)) (EP ν) ?_
    intro k ψ b' hψ hb hcont
    exact hFE ω l hω hl s ω' hConj f hf.1 hf.2 EP DP hEPm hEPc k ψ b' DM
      (fun i => (hψ i).1) hb hcont (fun i => EQ (ψ i)) DQ (fun i => hEQm _ (hψ i))
      (fun i => hEQc _ (hψ i)) ν hν hwν
  · constructor
    · intro ω l hω hl s f hf M' DM hMm hMc
      let ω' := kpEisensteinWeylCharacter D c σ hσ s ω
      have hConj := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ s ω ω').mpr rfl
      obtain ⟨m, u, a, _, ha, hc', he⟩ := expand ω l hω hl s ω' hConj f hf M' DM hMm hMc
      intro ν₀
      obtain ⟨T, d, V, hT', hV, hν₀, hg⟩ := hRootsM ω l hω hl s f hf.1 hf.2 m u a DM ha hc' ν₀
      refine ⟨T, d, V, hT', hV, hν₀, fun g => ?_⟩
      obtain ⟨h, hd, heq⟩ := hg g
      exact ⟨h, hd, fun ν hν hD => by rw [he ν hD g]; exact heq ν hν hD⟩
    · intro ω l hω hl f hf
      exact hRootsE ω l hω hl f hf.1 hf.2

/-- Common-domain continuation for the compact-finite Borel model of the KP cover. -/
theorem kpCoverKFiniteSections : KPCoverKFiniteSectionsStatement.{u} :=
  kFiniteSections_of_commonDomain kpCoverEisensteinInstance
    (kpCoverTorusCommonDomainReduction coverEisensteinTheorem.{u,u}
      coverTorusConstantTermCriterion.{u,u} kpCoverTorusIntertwiningSingularities)

end Langlands.KazhdanPatterson
