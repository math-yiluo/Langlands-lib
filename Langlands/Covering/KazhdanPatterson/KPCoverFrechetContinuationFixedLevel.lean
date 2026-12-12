import Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationReduction
import Langlands.Covering.CentralCoverPerCoveringStatements

/-! # Fréchet continuation of the Kazhdan–Patterson Eisenstein series from the fixed-level part at its cover

`KPCoverFrechetContinuationStatement` asks for the Fréchet form of the meromorphic continuation
of the Kazhdan–Patterson Eisenstein series of every smooth section `f ∈ 𝓕₀(ω)` of finite level,
for arbitrary cocycle data `D`. This module derives it from the fixed-level part of the smooth
Eisenstein statement for one covering, `CoverSmoothEisensteinSeriesFixedLevelFor`, read only at
the Kazhdan–Patterson covers `kpCoverProjection D` with the rational lifts
`kpCoverRationalLift D σ` of the data of the statement.

* `KPCoverFrechetContinuationFixedLevelReductionStatement`: the implication, proved by
  `kpCoverFrechetContinuationFixedLevelReduction`.
* `kpCoverFrechetContinuationReduction_of_fixedLevelReduction`: the published reduction
  `KPCoverFrechetContinuationReductionStatement`, from `CoverSmoothEisensteinSeriesStatement`,
  follows from this one.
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

/-- **Per-covering reduction of the Fréchet continuation.** Suppose that, for the data of
`KPCoverFrechetContinuationStatement` that determine the cover (the number field `K`, the degree
`n`, the rank `r`, the finite group `A` killed by `n`, the cocycle data `D` with local topologies
satisfying `hOpen` and `hπ`, and the splitting `σ` of `GL_r(K)` over the adelic projection), the
fixed-level part `CoverSmoothEisensteinSeriesFixedLevelFor` of the smooth Eisenstein statement
holds for the covering `kpCoverProjection D` of `GL_r(𝔸_K)`, with the adelic topology of `D` and
the rational lift `kpCoverRationalLift D σ`. Then `KPCoverFrechetContinuationStatement` holds. -/
def KPCoverFrechetContinuationFixedLevelReductionStatement : Prop :=
  (∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (_hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (_hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (_hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x),
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    CoverSmoothEisensteinSeriesFixedLevelFor.{u, max u w} K (kpLinearScheme K r)
      D.cocycle.Extension (kpCoverProjection D) (kpCoverRationalLift D σ)) →
  KPCoverFrechetContinuationStatement.{u, w}

section Reduction

local notation "pStd" => StandardParabolicFamily.p (family _ _) (kpBorelIndex _ _)

private local instance kpLinearScheme_locallyOfFiniteType'' {K : Type u} [Field K]
    [NumberField K] {r : ℕ} : LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpBorelMonoFactor'' {K : Type u} [Field K] [NumberField K] {r : ℕ}
    (I : StandardIndex K (kpLinearScheme K r) (family K r).i (family K r).ν) :
    Mono (CommGroupScheme.groupHom ((family K r).f I)).hom.hom.left :=
  ((family K r).rootPresentation I).mono_groupHom_f

private local instance kpBorelWeylFintype' {K : Type u} [Field K] [NumberField K] {r : ℕ} :
    Fintype (relativeWeylGroup (family K r).i) :=
  have := Langlands.GroupScheme.ArthurRelative.finite_relativeWeylGroup
    (family K r).connectedReductive (family K r).maximalSplit
  Fintype.ofFinite _

/-- The fixed-level part of the smooth Eisenstein statement at the Kazhdan–Patterson covers,
applied to the standard Borel subgroup of `GL_r`, gives the Fréchet-valued continuation of the
Kazhdan–Patterson Eisenstein series of every section in `𝓕₀(ω)`. -/
theorem kpCoverFrechetContinuationFixedLevelReduction :
    KPCoverFrechetContinuationFixedLevelReductionStatement.{u, w} := by
  intro hfix K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hω hl Eis U hEis hU f hf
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
  have hstmt := hfix K n r A D hOpen hπ hA σ hσ _ _ _ _ pStd
    (StandardParabolicFamily.iU (family K r) (kpBorelIndex K r))
    (StandardParabolicFamily.l (family K r) (kpBorelIndex K r))
    (StandardParabolicFamily.a (family K r) (kpBorelIndex K r))
    (StandardParabolicFamily.rootPresentation (family K r) (kpBorelIndex K r))
    kpBorelSplitComponent_isSplitTorus kpBorelDiagonal_isSplitTorus
    (family K r).connectedReductive ((family K r).isUnipotentRadical (kpBorelIndex K r))
    (kpStandardBorelUnipotentLift D hA)
    (isUnipotentLift_kpStandardBorelUnipotentLift D hA hOpen hπ σ hσ)
    (AdelicBlockEisensteinGeometry.standardCompactPoints K r)
    (isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)) rho hN hrho hsmooth hcalc
    (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact K r)
  obtain ⟨E', Dom, hE'⟩ := (hstmt _ J hlev inf_le_right hJfin).1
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

/-- The reduction from the smooth Eisenstein statement on all finite central coverings,
`KPCoverFrechetContinuationReductionStatement`, follows from the per-covering reduction: the
statement on all coverings, read at the Kazhdan–Patterson cover (a finite central covering by
`isFiniteCentralCovering_kpCoverProjection`, with the rational lift of
`isRationalLift_kpCoverRationalLift`), gives its fixed-level part there. -/
theorem kpCoverFrechetContinuationReduction_of_fixedLevelReduction :
    KPCoverFrechetContinuationReductionStatement.{u, w} := by
  intro h
  refine kpCoverFrechetContinuationFixedLevelReduction ?_
  intro K _ _ _ n _ r A _ _ D _ _ hOpen hπ _ σ hσ
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  intro P M U B _ _ p _ iU l a rp _ _ _ hB hT hG hU jU hjU K' hK N d rho hN hrho hsmooth hcalc
    hKmax
  exact (h K (kpLinearScheme K r) P M U B p iU l a rp hB hT hG hU D.cocycle.Extension
    (kpCoverProjection D) (kpCoverRationalLift D σ) jU
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
    (isRationalLift_kpCoverRationalLift D σ hσ) hjU K' hK rho hN hrho hsmooth hcalc hKmax).1

end Langlands.KazhdanPatterson
