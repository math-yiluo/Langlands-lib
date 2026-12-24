import Langlands.Endoscopy.GenericIntertwining.LineInducing

/-! # Regular chains from a single positive line at the source -/

open Filter
open scoped ValuativeRel
set_option maxHeartbeats 350000
noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uW

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.ActualCommonLeviV3
open Aubert.General Induction DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor UnramifiedOperatorFamily
open CompactInduction
attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

open StandardIntertwining DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison
open DynamicCommonLeviPresentationReduction DynamicCommonLeviPresentations
open Langlands.GroupScheme.MatrixRepresentation

attribute [local instance]
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

section Steps

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {χ ψ ξ α : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {s t e : cocharacterLattice S}

open ClassicalTable SignedPermutation HarmonicAnalysis

namespace CompactModel

variable {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)} {p : LiftProduct a b w}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uW} ℂ (levi χ)} {m : ℕ}
    {v σ : SignedPermutation m} {r : Root m}

/-- The geometric and inducing data for one maximal move. The character line
and the representation are both specified at the original source. -/
structure PositiveStep (C : CompactModel i) (p : LiftProduct a b w)
    (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ))
    (A : SmoothRep.{0,u,uW} ℂ (levi χ)) (v σ : SignedPermutation m) (r : Root m) where
  s : cocharacterLattice S
  t : cocharacterLattice S
  e : cocharacterLattice S
  pos : Positions i s t e χ ψ ξ a.rep b.rep
  d₀ : BlockWeights m
  d₁ : BlockWeights m
  d₂ : BlockWeights m
  pairings : BlockPairings i s t e d₀ d₁ d₂ v σ
  move : MaximalMove v σ r
  ha : a.rep ∈ C.K
  hb : b.rep ∈ C.K
  hw : w.rep ∈ C.K
  positive : Y.Positive
  admissible : A.IsAdmissible
  finite : A.HasFiniteLength

namespace PositiveStep

variable (X : PositiveStep C p Y A v σ r)

include X in
theorem centralizer : Dynamic.centralizer (moved χ a.rep) = Dynamic.centralizer ψ :=
  centralizer_eq C.level a ⟨X.s, X.pos.source⟩ ⟨X.t, X.pos.middle⟩

/-- All three continuations come from the interior of the simultaneous domain. -/
def presentation : C.ContinuedStep a b X.pos (middleRep A a) :=
  ContinuedStep.fullStart (middleRep_admissible A a X.admissible) (middleRep_finite A a X.finite)
    (ContinuedStep.hasInterior X.pairings X.move (middleRep_admissible A a X.admissible)
      (middleRep_finite A a X.finite))

abbrev line := Y.atLift a X.centralizer

abbrev equiv := atLiftEquiv Y A a X.centralizer

theorem converges : ∀ᶠ z in TorusLine.naturals, X.line.point z ∈ X.presentation.initial :=
  X.positive.eventually_initial C a b X.pos (middleRep A a) X.pairings X.move
    (middleRep_admissible A a X.admissible) (middleRep_finite A a X.finite)

theorem regular (q : ℂ) : ∀ᶠ z in 𝓝[≠] q, X.line.point z ∈ X.presentation.regular := by
  obtain ⟨z, hz⟩ := X.converges.exists
  exact X.presentation.eventually_regular X.line (X.presentation.initial_regular hz) q

variable [MeasurableSpace F] [BorelSpace F] (T : C.IntegralLift) (μ₀ : AdditiveHaarMeasure F)

/-- The continued integral of the full prefix, on the original inducing family. -/
def family : IntegralFamily T μ₀ w (lineSource Y A) :=
  X.presentation.totalFamily p X.line X.equiv (atLiftEquiv_constant Y A a X.centralizer)
    μ₀ T X.ha X.hb X.hw

variable {T μ₀}
    {U : Subgroup (RationalPoint F G.X)} {ρ : U →* ℂˣ}
    {c : ℂ → Root m → ℂ}
    {L : ∀ z, Whittaker.functionals U ρ ((datum χ).ind (lineSource Y A z))}
    {M : ∀ z, Whittaker.functionals U ρ ((datum ψ).ind (a.act (lineSource Y A z)))}
    {R : ∀ z, Whittaker.functionals U ρ ((datum ξ).ind (w.act (lineSource Y A z)))}
    {q : ℂ}

/-- A one-move chain, tested directly on its total operator. -/
theorem single (X : PositiveStep C p Y A (SignedPermutation.initial m) σ r)
    (step : ∀ᶠ z in 𝓝[≠] q, ∀ hz : (X.family T μ₀).domain z,
      MaximalInput (w := w) (ρ := ρ) (V := A)
        ⟨lineSource Y A z, (X.family T μ₀).J z hz, L z, R z⟩ (c z r)) :
    (X.family T μ₀).ChainAlong c σ L R q TorusLine.naturals where
  isOpen := X.presentation.isOpen.preimage X.line.continuous
  converges := X.converges
  chain := by
    filter_upwards [X.regular q, step] with z hz hs
    exact ⟨hz, RegularChain.single X.move (hs hz)⟩

/-- Append one more maximal comparison. The step supplies its own initial
overlap and its own identification of the middle inducing representation. -/
theorem snoc {B : IntegralFamily T μ₀ a (lineSource Y A)}
    (previous : B.ChainAlong c v L M q TorusLine.naturals)
    (step : ∀ᶠ z in 𝓝[≠] q, ∀ hz : X.line.point z ∈ X.presentation.regular,
      MaximalInput (X.presentation.split p μ₀ ⟨X.line.point z, hz⟩ (X.equiv z)
        (L z) (R z) (M z)).right (c z r)) :
    (X.family T μ₀).ChainAlong c σ L R q TorusLine.naturals :=
  X.presentation.snoc_along p X.line X.equiv (atLiftEquiv_constant Y A a X.centralizer)
    X.ha X.hb X.hw X.pairings X.move previous X.converges step

end PositiveStep
end CompactModel
end Steps
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
