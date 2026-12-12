import Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationReduction
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy
import Langlands.Covering.KazhdanPatterson.KPCoverBorelData
import Langlands.Covering.CentralCoverEisensteinStatements
import Langlands.Covering.CentralCoverUniformGrowthFrechetInstances
import Langlands.Analysis.Meromorphic.CoordinateGluing

/-! # Fréchet continuation of the Kazhdan–Patterson Eisenstein series of compact-finite sections

`KPCoverFrechetContinuationStatement` asks for the Fréchet form of the meromorphic continuation
of the Kazhdan–Patterson Eisenstein series of every smooth section `f ∈ 𝓕₀(ω)` of finite level.
This module states its restriction to the sections that are finite under the preimage of the
archimedean standard compact subgroup, for arbitrary cocycle data, and derives the restriction
from the `K_∞`-finite theorem on finite central coverings.

* `KPCoverFrechetContinuationKFiniteStatement`: the restricted statement.
* `kpCoverFrechetContinuationKFinite_of_frechetContinuation`: the full statement implies it.
* `KPCoverFrechetContinuationKFiniteReductionStatement`: the implication from
  `CoverEisensteinMeromorphicContinuationStatement`, proved by
  `kpCoverFrechetContinuationKFiniteReduction`.
* `kpCoverFrechetContinuationKFinite_of_coverEisensteinTheorem`: the same from
  `CoverEisensteinTheoremStatement`.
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

/-- Meromorphic continuation of the Kazhdan–Patterson Eisenstein series in the Fréchet form, for
the sections that are finite under the archimedean compact subgroup. The data and the
hypotheses on the continuation `Eis` with domain of holomorphy `U` are those of
`KPCoverFrechetContinuationStatement`; the conclusion is asserted for the sections
`f ∈ 𝓕₀(ω)` whose right translates by the preimage in the cover of the archimedean standard
compact subgroup `kpArchimedeanCompact K r` span a finite-dimensional space. For such `f`,
every closed matrix embedding and every smooth atlas of `GL_r`, near every point
`ν ↦ Eis ν f` is a meromorphic function with values in one Fréchet space of right `L`-invariant
functions of uniform moderate growth with exponent `R` on `σ(GL_r(K)) \ E`, for a finite-level
subgroup `L` (`IsKPFrechetMeromorphic`). -/
def KPCoverFrechetContinuationKFiniteStatement : Prop :=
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
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f →
        letI := D.adelicTopology
        ∀ {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N)) (hN : 0 < N)
          (hrho : IsClosedSubgroup rho)
          (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
          (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth),
          IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (kpCoverProjection D)
            (kpCoverRationalLift D σ) (fun ν => Eis ν f) (fun _ => True)

/-- The statement for all smooth sections of finite level implies its restriction to the
compact-finite sections. -/
theorem kpCoverFrechetContinuationKFinite_of_frechetContinuation
    (h : KPCoverFrechetContinuationStatement.{u, w}) :
    KPCoverFrechetContinuationKFiniteStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hω hl Eis U hEis hU f hf _
  exact h K n r A D c hOpen hπ hA σ hσ ε ω l hω hl Eis U hEis hU f hf

/-- **Reduction of the compact-finite Fréchet continuation.** The Fréchet form of the
meromorphic continuation of Eisenstein series on finite central coverings
(`CoverEisensteinMeromorphicContinuationStatement`, at the universe `max u w` of the
Kazhdan–Patterson cover) implies `KPCoverFrechetContinuationKFiniteStatement`. -/
def KPCoverFrechetContinuationKFiniteReductionStatement : Prop :=
  CoverEisensteinMeromorphicContinuationStatement.{u, max u w} →
    KPCoverFrechetContinuationKFiniteStatement.{u, w}

section Reduction

local notation "pStd" => StandardParabolicFamily.p (family _ _) (kpBorelIndex _ _)

private local instance kpLinearScheme_locallyOfFiniteType''' {K : Type u} [Field K]
    [NumberField K] {r : ℕ} : LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpBorelMonoFactor''' {K : Type u} [Field K] [NumberField K] {r : ℕ}
    (I : StandardIndex K (kpLinearScheme K r) (family K r).i (family K r).ν) :
    Mono (CommGroupScheme.groupHom ((family K r).f I)).hom.hom.left :=
  ((family K r).rootPresentation I).mono_groupHom_f

private local instance kpBorelWeylFintype'' {K : Type u} [Field K] [NumberField K] {r : ℕ} :
    Fintype (relativeWeylGroup (family K r).i) :=
  have := Langlands.GroupScheme.ArthurRelative.finite_relativeWeylGroup
    (family K r).connectedReductive (family K r).maximalSplit
  Fintype.ofFinite _

/-- The `K_∞`-finite Fréchet continuation on finite central coverings, applied to the standard
Borel subgroup of `GL_r` on the Kazhdan–Patterson cover, gives the Fréchet-valued continuation
of the Kazhdan–Patterson Eisenstein series of every compact-finite section in `𝓕₀(ω)`. -/
theorem kpCoverFrechetContinuationKFiniteReduction :
    KPCoverFrechetContinuationKFiniteReductionStatement.{u, w} := by
  intro hBL K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hω hl Eis U hEis hU f hf hfK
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
      (kpEisensteinSeries D σ) f (fun ν => Eis ν f) :=
    ⟨1 + 2 * ∑ k, |l k|, fun ν hν F hF =>
      hEis ν (isKPEisensteinDominant_of_isKPRegularParameter l hν) f hf F hF⟩
  have hm₂ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U := hU f hf
  have heq : EqOn E₁ (fun ν => Eis ν f) (Dom ∩ U) := hc₁.eqOn hc₂ hm₁ hm₂
  have hopen : IsOpen (Dom ∩ U) := (hm₁ 1).1.inter (hm₂ 1).1
  have hdense : Dense (Dom ∩ U) := (hm₁ 1).2.1.inter_of_isOpen_left (hm₂ 1).2.1 (hm₁ 1).1
  exact IsKPFrechetMeromorphic.congrOn rho hN hrho hsmooth hcalc _ _ hfrech hopen hdense heq

end Reduction

/-- The `K_∞`-finite theorem on finite central coverings, `CoverEisensteinTheoremStatement` at
the universe `max u w`, implies `KPCoverFrechetContinuationKFiniteStatement` through its first
conjunct. -/
theorem kpCoverFrechetContinuationKFinite_of_coverEisensteinTheorem
    (h : CoverEisensteinTheoremStatement.{u, max u w}) :
    KPCoverFrechetContinuationKFiniteStatement.{u, w} :=
  kpCoverFrechetContinuationKFiniteReduction h.1

end Langlands.KazhdanPatterson
