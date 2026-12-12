import Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationKFinite
import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation

/-! # Fréchet continuation for one compact-finite Eisenstein section

The continuation is given only for the chosen section. The argument follows
`kpCoverFrechetContinuationKFiniteReduction` with the continuation theorem on finite
central coverings and the uniqueness comparison applied to that section alone.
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

section Reduction

local notation "pStd" => StandardParabolicFamily.p (family _ _) (kpBorelIndex _ _)

private local instance kpLinearScheme_locallyOfFiniteTypeReg {K : Type u} [Field K]
    [NumberField K] {r : ℕ} : LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpBorelMonoFactorReg {K : Type u} [Field K] [NumberField K] {r : ℕ}
    (I : StandardIndex K (kpLinearScheme K r) (family K r).i (family K r).ν) :
    Mono (CommGroupScheme.groupHom ((family K r).f I)).hom.hom.left :=
  ((family K r).rootPresentation I).mono_groupHom_f

private local instance kpBorelWeylFintypeReg {K : Type u} [Field K] [NumberField K] {r : ℕ} :
    Fintype (relativeWeylGroup (family K r).i) :=
  have := Langlands.GroupScheme.ArthurRelative.finite_relativeWeylGroup
    (family K r).connectedReductive (family K r).maximalSplit
  Fintype.ofFinite _

/-- The comparison underlying `kpCoverFrechetContinuationKFiniteReduction` for a single
compact-finite section. Only the continuation of that section needs to be given. -/
def KPCoverFrechetContinuationSingleSectionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
    IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f →
    ∀ (Φ : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (U : Set (Fin r → ℂ)),
    (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Φ ν = kpEisensteinSeries D σ (F ν)) →
    (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Φ ν g) U) →
    letI := D.adelicTopology
    ∀ {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N)) (hN : 0 < N)
      (hrho : IsClosedSubgroup rho)
      (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
      (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth),
      IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (kpCoverProjection D)
        (kpCoverRationalLift D σ) Φ (fun _ => True)

/-- A scalar continuation of one compact-finite section admits local meromorphic
representatives in spaces of functions of uniform moderate growth. -/
theorem isKPFrechetMeromorphic_of_compactFiniteSection :
    KPCoverFrechetContinuationSingleSectionStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hω hl f hf hfK Φ U hEis hm₂
  have hBL := coverEisensteinMeromorphicContinuation.{u, max u w}
  let := D.adelicTopology
  intro N d rho hN hrho hsmooth hcalc
  let := D.adelic_isTopologicalGroup hOpen
  let e := kpBorelParameterEquiv K r
  have hAut := isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections
    D σ c hOpen hπ hA hσ rho hN hrho hsmooth hcalc hω hl
    ((mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ).mpr ⟨hf, hfK⟩)
  rw [kpArchimedeanCompact_eq_comap_ofInfinite] at hAut
  obtain ⟨E', hE', hFr⟩ := hBL K (kpLinearScheme K r) _ _ _ _ pStd
    (StandardParabolicFamily.iU (family K r) (kpBorelIndex K r))
    (StandardParabolicFamily.l (family K r) (kpBorelIndex K r))
    (StandardParabolicFamily.a (family K r) (kpBorelIndex K r))
    (StandardParabolicFamily.rootPresentation (family K r) (kpBorelIndex K r))
    kpBorelSplitComponent_isSplitTorus kpBorelDiagonal_isSplitTorus
    (family K r).connectedReductive ((family K r).isUnipotentRadical (kpBorelIndex K r))
    D.cocycle.Extension (kpCoverProjection D) (kpCoverRationalLift D σ)
    (kpStandardBorelUnipotentLift D hA) (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
    (isRationalLift_kpCoverRationalLift D σ hσ)
    (isUnipotentLift_kpStandardBorelUnipotentLift D hA hOpen hπ σ hσ)
    (AdelicBlockEisensteinGeometry.standardCompactPoints K r)
    (isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)) rho hN hrho hsmooth hcalc f
    (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact K r) hAut
  -- The continuation in diagonal coordinates.
  let E₁ : (Fin r → ℂ) → D.cocycle.Extension → ℂ := fun ν => E' (e ν)
  have hfrech : IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (kpCoverProjection D)
      (kpCoverRationalLift D σ) E₁ (fun _ => True) := by
    intro ν₀
    obtain ⟨W, hW, R, L, hL, F', DW, hF'm, hF'eq⟩ := hFr r e ν₀
    exact ⟨W, hW, R, L, hL, F', DW, hF'm, fun ν hν => ⟨(hF'eq ν hν).1, trivial⟩⟩
  -- Pointwise meromorphy of `E₁` with one domain, glued from the local Fréchet charts.
  have hdata (t₀ : Fin r → ℂ) :
      HasLocalMeromorphicData (fun (g : D.cocycle.Extension) ν => E₁ ν g) t₀ := by
    obtain ⟨W, ht₀, R, L, -, F', DW, hF'm, hF'eq⟩ := hFr r e t₀
    refine hasLocalMeromorphicData_of_isMeromorphicOn hF'm
      (UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho (kpCoverProjection D)
        (kpCoverRationalLift D σ) hN hrho R L) (fun t ht g => ?_) ht₀
    rw [Langlands.Covering.CentralCover.UniformGrowthFrechetSpace.evalCLM_apply,
      (hF'eq t ht).1]
  obtain ⟨Dom, hm₁⟩ := exists_isMeromorphicOn_of_local hdata
  have hc₁ : IsKPEisensteinContinuation (kpNumberFieldAdelicProjection D)
      (kpEisensteinSeries D σ) f E₁ :=
    (isKPEisensteinContinuation_iff_character D c σ hOpen hπ hA hσ hf E').mpr hE'
  have hc₂ : IsKPEisensteinContinuation (kpNumberFieldAdelicProjection D)
      (kpEisensteinSeries D σ) f Φ :=
    ⟨1 + 2 * ∑ k, |l k|, fun ν hν F hF =>
      hEis ν (isKPEisensteinDominant_of_isKPRegularParameter l hν) F hF⟩
  have heq : EqOn E₁ Φ (Dom ∩ U) := hc₁.eqOn hc₂ hm₁ hm₂
  have hopen : IsOpen (Dom ∩ U) := (hm₁ 1).1.inter (hm₂ 1).1
  have hdense : Dense (Dom ∩ U) := (hm₁ 1).2.1.inter_of_isOpen_left (hm₂ 1).2.1 (hm₁ 1).1
  exact IsKPFrechetMeromorphic.congrOn rho hN hrho hsmooth hcalc _ _ hfrech hopen hdense heq

end Reduction

end Langlands.KazhdanPatterson
