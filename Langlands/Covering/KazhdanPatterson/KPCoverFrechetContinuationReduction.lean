import Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationInputs
import Langlands.Covering.CentralCoverSmoothEisensteinStatements
import Langlands.Covering.KazhdanPatterson.KPCoverBorelContinuationTransport
import Langlands.Covering.KazhdanPatterson.KPCoverBorelContinuationDomains
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering

/-! # Fréchet continuation of the Kazhdan–Patterson Eisenstein series from the covering theorem

The smooth covering form of Bernstein–Lapid's meromorphic continuation,
`CoverSmoothEisensteinSeriesStatement`, specializes to the standard Borel subgroup of `GL_r`
on the Kazhdan–Patterson cover `E` of `GL_r(𝔸)`. This module derives
`KPCoverFrechetContinuationStatement` from it, for arbitrary cocycle data.

* `isCoverSmoothAutomorphicFunctionOn_kpEisensteinSections`: every inducing section in `𝓕₀(ω)`
  is a smooth function on the quotient by the lifted standard Borel, of finite level, finite
  under the archimedean enveloping centre and of moderate growth.
* `isFiniteLevelSubgroup_inf_comap_standardCompactPoints`: intersecting a finite-level subgroup
  with the preimage of the standard maximal compact subgroup keeps it of finite level.
* `kpCoverFrechetContinuation_of_coverSmoothEisensteinSeries`: the reduction.
* `KPCoverFrechetContinuationReductionStatement`, proved by
  `kpCoverFrechetContinuationReduction`: the reduction as a proposition.
-/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter NumberField Set Topology
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

section Level

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type*} [Group E]
  [TopologicalSpace E] {π : E →* AdelicGroupPoints K (kpLinearScheme K r)}

/-- Intersecting a finite-level subgroup with the preimage of the standard maximal compact
subgroup of `GL_r(𝔸)` gives a finite-level subgroup, when the projection is continuous. -/
theorem isFiniteLevelSubgroup_inf_comap_standardCompactPoints {L₀ : Subgroup E}
    (hL₀ : IsFiniteLevelSubgroup π L₀) (hπc : Continuous π) :
    IsFiniteLevelSubgroup π
      (L₀ ⊓ (AdelicBlockEisensteinGeometry.standardCompactPoints K r).comap π) := by
  obtain ⟨hinf, V, hV, hVL⟩ := hL₀
  refine ⟨fun y hy => hinf y hy.1, ?_⟩
  let O : Set E := π ⁻¹' ((AdelicGroupPoints.finite K (kpLinearScheme K r)) ⁻¹'
    (AdelicBlockEisensteinGeometry.standardFiniteCompactPoints K r : Set _))
  have hO : O ∈ 𝓝 (1 : E) := by
    refine (((AdelicBlockEisensteinGeometry.standardFiniteCompactPoints K r).isOpen.preimage
      (AdelicGroupPoints.finite K (kpLinearScheme K r)).continuous).preimage hπc).mem_nhds ?_
    show AdelicGroupPoints.finite K (kpLinearScheme K r) (π 1) ∈
      (AdelicBlockEisensteinGeometry.standardFiniteCompactPoints K r : Set _)
    rw [map_one, map_one]
    exact one_mem (AdelicBlockEisensteinGeometry.standardFiniteCompactPoints K r)
  refine ⟨V ∩ O, inter_mem hV hO, fun y hy hy1 => ⟨hVL y hy.1 hy1, ?_⟩⟩
  show π y ∈ AdelicBlockEisensteinGeometry.standardCompactPoints K r
  rw [AdelicBlockEisensteinGeometry.mem_standardCompactPoints_iff, hy1]
  exact ⟨one_mem _, hy.2⟩

end Level

section Sections

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : A, a ^ n = 1)
  (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)
  {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

include hN hrho in
/-- Every inducing section `f ∈ 𝓕₀(ω)` is a smooth function on the quotient of the cover by
the lift of the standard Borel subgroup: left invariant, smooth of finite level, finite under
the archimedean enveloping centre and of moderate growth. -/
theorem isCoverSmoothAutomorphicFunctionOn_kpEisensteinSections
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    {f : D.cocycle.Extension → ℂ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω) :
    letI := D.adelicTopology
    IsCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho (kpCoverProjection D)
      (kpStandardBorelCoverSubgroup D σ hpowers) f := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨hc, hs, hlev, _⟩ := (mem_borelInducedFunctions (kpNumberFieldAdelicProjection D)
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) _ _ ω f).mp
      (Submodule.mem_inf.mp hf).1
  refine ⟨isLeftInvariantUnder_kpStandardBorelCoverSubgroup D σ hpowers hOpen hπ hσ hf,
    isSmoothFunction_of_generalLinear (kpCoverProjection D) hc ?_ ?_, ?_,
    kpEisensteinSection_hasCoverModerateGrowth D σ c hOpen hπ hpowers hσ rho hN hrho hω hl hf⟩
  · simpa only [generalLinearMatrixProjection_kpCoverProjection] using hs
  · simpa only [generalLinearMatrixProjection_kpCoverProjection] using hlev
  · apply isCenterFinite_of_generalLinear (kpCoverProjection D) hsmooth hcalc
    · simpa only [generalLinearMatrixProjection_kpCoverProjection] using
        kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ
    · simpa only [generalLinearMatrixProjection_kpCoverProjection] using hs
    · simpa only [generalLinearMatrixProjection_kpCoverProjection] using
        kpEisensteinSection_isCenterFinite D σ c hOpen hπ hpowers hσ ω hf

end Sections

section Reduction

local notation "pStd" => StandardParabolicFamily.p (family _ _) (kpBorelIndex _ _)

private local instance kpLinearScheme_locallyOfFiniteType' {K : Type u} [Field K] [NumberField K]
    {r : ℕ} : LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpBorelMonoFactor' {K : Type u} [Field K] [NumberField K] {r : ℕ}
    (I : StandardIndex K (kpLinearScheme K r) (family K r).i (family K r).ν) :
    Mono (CommGroupScheme.groupHom ((family K r).f I)).hom.hom.left :=
  ((family K r).rootPresentation I).mono_groupHom_f

private local instance kpBorelWeylFintype {K : Type u} [Field K] [NumberField K] {r : ℕ} :
    Fintype (relativeWeylGroup (family K r).i) :=
  have := Langlands.GroupScheme.ArthurRelative.finite_relativeWeylGroup
    (family K r).connectedReductive (family K r).maximalSplit
  Fintype.ofFinite _

/-- Real parts sufficiently far apart make a shifted exponent dominant. -/
theorem isKPEisensteinDominant_of_isKPRegularParameter {r : ℕ} (l : Fin r → ℝ)
    {ν : Fin r → ℂ} (hν : IsKPRegularParameter (1 + 2 * ∑ k, |l k|) ν) :
    IsKPEisensteinDominant (fun i => l i + (ν i).re) := by
  intro i j hij
  have hi : |l i| ≤ ∑ k, |l k| :=
    Finset.single_le_sum (f := fun k => |l k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
  have hj : |l j| ≤ ∑ k, |l k| :=
    Finset.single_le_sum (f := fun k => |l k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have h := hν i j hij
  have h1 := neg_abs_le (l i)
  have h2 := le_abs_self (l j)
  dsimp only
  linarith

/-- The smooth covering form of Bernstein–Lapid's meromorphic continuation, applied to the
standard Borel subgroup of `GL_r` on the Kazhdan–Patterson cover, gives the Fréchet-valued
continuation of the Kazhdan–Patterson Eisenstein series of every section in `𝓕₀(ω)`. -/
theorem kpCoverFrechetContinuation_of_coverSmoothEisensteinSeries
    (h : CoverSmoothEisensteinSeriesStatement.{u, max u w}) :
    KPCoverFrechetContinuationStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hω hl Eis U hEis hU f hf
  let := D.adelicTopology
  intro N d rho hN hrho hsmooth hcalc
  let := D.adelic_isTopologicalGroup hOpen
  let e := kpBorelParameterEquiv K r
  have hcov := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  have hauto := isCoverSmoothAutomorphicFunctionOn_kpEisensteinSections D σ c hOpen hπ hA hσ
    rho hN hrho hsmooth hcalc hω hl hf
  obtain ⟨-, ⟨-, -, L₀, hL₀, hfL₀⟩, ⟨J, hJfin, hJ⟩, -⟩ := id hauto
  have hlev := isFiniteLevelSubgroup_inf_comap_standardCompactPoints hL₀
    hcov.isCoveringMap.continuous
  have hstmt := h K (kpLinearScheme K r) _ _ _ _ pStd
    (StandardParabolicFamily.iU (family K r) (kpBorelIndex K r))
    (StandardParabolicFamily.l (family K r) (kpBorelIndex K r))
    (StandardParabolicFamily.a (family K r) (kpBorelIndex K r))
    (StandardParabolicFamily.rootPresentation (family K r) (kpBorelIndex K r))
    kpBorelSplitComponent_isSplitTorus kpBorelDiagonal_isSplitTorus
    (family K r).connectedReductive ((family K r).isUnipotentRadical (kpBorelIndex K r))
    D.cocycle.Extension (kpCoverProjection D) (kpCoverRationalLift D σ)
    (kpStandardBorelUnipotentLift D hA) hcov (isRationalLift_kpCoverRationalLift D σ hσ)
    (isUnipotentLift_kpStandardBorelUnipotentLift D hA hOpen hπ σ hσ)
    (AdelicBlockEisensteinGeometry.standardCompactPoints K r)
    (isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)) rho hN hrho hsmooth hcalc
    (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact K r)
  obtain ⟨E', Dom, hE'⟩ := (hstmt.1 _ J hlev inf_le_right hJfin).1
  obtain ⟨⟨hmer, R₀, hR₀⟩, -, hfre⟩ :=
    hE' f ⟨hauto, fun y hy g => hfL₀ y hy.1 g, hJ⟩
  -- The continuation in diagonal coordinates.
  let E₁ : (Fin r → ℂ) → D.cocycle.Extension → ℂ := fun ν => E' f (e ν)
  have hfrech : IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (kpCoverProjection D)
      (kpCoverRationalLift D σ) E₁ (fun _ => True) := by
    intro ν₀
    obtain ⟨W, hW, R, L, hL, F', hF'm, hF'eq⟩ := hfre r e ν₀
    exact ⟨W, hW, R, L, hL, F', _, hF'm, fun ν hν => ⟨hF'eq ν hν, trivial⟩⟩
  have hc₁ : IsKPEisensteinContinuation (kpNumberFieldAdelicProjection D)
      (kpEisensteinSeries D σ) f E₁ :=
    (isKPEisensteinContinuation_iff_character D c σ hOpen hπ hA hσ hf (E' f)).mpr
      ⟨R₀, fun lam hlam => hR₀ lam hlam⟩
  have hc₂ : IsKPEisensteinContinuation (kpNumberFieldAdelicProjection D)
      (kpEisensteinSeries D σ) f (fun ν => Eis ν f) :=
    ⟨1 + 2 * ∑ k, |l k|, fun ν hν F hF =>
      hEis ν (isKPEisensteinDominant_of_isKPRegularParameter l hν) f hf F hF⟩
  have hm₁ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => E₁ ν g) (e ⁻¹' Dom) :=
    fun g => (hmer g).2 r e
  have hm₂ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U := hU f hf
  have heq : EqOn E₁ (fun ν => Eis ν f) (e ⁻¹' Dom ∩ U) := hc₁.eqOn hc₂ hm₁ hm₂
  have hopen : IsOpen (e ⁻¹' Dom ∩ U) := (hm₁ 1).1.inter (hm₂ 1).1
  have hdense : Dense (e ⁻¹' Dom ∩ U) := (hm₁ 1).2.1.inter_of_isOpen_left (hm₂ 1).2.1 (hm₁ 1).1
  exact IsKPFrechetMeromorphic.congrOn rho hN hrho hsmooth hcalc _ _ hfrech hopen hdense heq

end Reduction

/-- **Reduction of the Fréchet continuation.** The smooth covering form of Bernstein–Lapid's
meromorphic continuation of Eisenstein series (`CoverSmoothEisensteinSeriesStatement`, at the
universe `max u w` of the Kazhdan–Patterson cover) implies
`KPCoverFrechetContinuationStatement`. -/
def KPCoverFrechetContinuationReductionStatement : Prop :=
  CoverSmoothEisensteinSeriesStatement.{u, max u w} → KPCoverFrechetContinuationStatement.{u, w}

theorem kpCoverFrechetContinuationReduction :
    KPCoverFrechetContinuationReductionStatement.{u, w} :=
  kpCoverFrechetContinuation_of_coverSmoothEisensteinSeries

end Langlands.KazhdanPatterson
