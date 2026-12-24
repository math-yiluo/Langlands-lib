import Langlands.Endoscopy.GenericIntertwining.PositiveChain
import Langlands.Endoscopy.GenericIntertwining.WeylEvaluation

/-! # Specializing a regular chain on a positive source line -/

open Filter
open scoped ValuativeRel
set_option maxHeartbeats 500000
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


namespace PositiveStep

variable (X : PositiveStep C p Y A v σ r)
    [MeasurableSpace F] [BorelSpace F] (T : C.IntegralLift) (μ₀ : AdditiveHaarMeasure F)

/-- A total function of the parameter for testing meromorphic continuation.
Only regular values of this unnormalized operator enter the comparison. -/
def unnormalized (z : ℂ) : ((datum χ).ind (lineSource Y A z)).IntertwiningMap
    ((datum ξ).ind (w.act (lineSource Y A z))) := by
  classical
  exact if hz : (X.family T μ₀).domain z then (X.family T μ₀).J z hz else 0

theorem unnormalized_eq (z : ℂ) (hz : (X.family T μ₀).domain z) :
    X.unnormalized T μ₀ z = (X.family T μ₀).J z hz := by
  classical
  exact dite_eq_left hz

/-- Analytic and normalization inputs for a family of intertwiners.
The ratio is imposed only on regular parameters in a punctured neighborhood. -/
structure NormalizingData {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [MeasurableSpace H] {V : Type uW} [AddCommGroup V] [Module ℂ V]
    {P Q : Parabolic H} (w : Lift P Q) (K : Subgroup H) (π : ℂ → Representation ℂ P.M V)
    (domain : ℂ → Prop) (J : ∀ z, domain z → (P.ind (π z)).IntertwiningMap (Q.ind (w.act (π z))))
    (ratio : ℂ → ℂ) where
  U : Subgroup H
  ρ : U →* ℂˣ
  left : JacquetCell U
  right : JacquetCell U
  ω : Module.Dual ℂ V
  ωw : Module.Dual ℂ V
  Ω : ∀ z, Whittaker.functionals U ρ (P.ind (π z))
  Ωw : ∀ z, Whittaker.functionals U ρ (Q.ind (w.act (π z)))
  D : Set ℂ
  B : Set ℂ
  B' : Set ℂ
  source : left.Continues ρ P K π ω Ω D B
  target : right.Continues ρ Q K
    (fun z => w.act (π z)) ωw Ωw D B'
  R : ∀ z, SameLeviFamily P.M (π z)
  κ : ℂ → ℂ
  analytic : AnalyticAt ℂ κ 0
  regular : ∀ f : ∀ z, P.sections (π z),
    Flat P K π f →
      ∀ (x : H) (l : Module.Dual ℂ V), AnalyticAt ℂ (fun z =>
        l (w.pullback.toParabolic.eval (π z)
          (R z P.toLevi w.pullback (f z)) x)) 0
  scaling : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ hz : domain z,
    ∀ f : P.sections (π z),
      w.normalizedOperator (π z) (R z) (κ z) f = ratio z • J z hz f

abbrev Specialization (ratio : ℂ → ℂ) :=
  NormalizingData w C.K.toSubgroup (lineSource Y A)
    (X.family T μ₀).domain (X.family T μ₀).J ratio

namespace Specialization

variable {X T μ₀} {ratio : ℂ → ℂ} (N : X.Specialization T μ₀ ratio)

abbrev normalized (z : ℂ) := w.normalizedOperator (lineSource Y A z) (N.R z) (N.κ z)

theorem scaling_eventually : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum χ).sections (lineSource Y A z),
    N.normalized z f = ratio z • X.unnormalized T μ₀ z f := by
  filter_upwards [X.regular 0, N.scaling] with z hz hs
  intro f
  rw [X.unnormalized_eq T μ₀ z hz]
  exact hs hz f

/-- Evaluate the normalized family with the original Jacquet functionals.
A regular point and agreement with the unnormalized operator are automatic. -/
def evaluations : w.LineEvaluations (lineSource Y A) (X.unnormalized T μ₀) N.normalized :=
  X.presentation.normalizedEvaluations p X.line X.equiv (atLiftEquiv_constant Y A a X.centralizer)
    μ₀ (X.presentation.initial_regular X.converges.exists.choose_spec) X.ha X.hb X.hw
    N.source N.target (X.unnormalized_eq T μ₀) N.R N.κ N.analytic N.regular N.scaling_eventually

end Specialization
end PositiveStep
end CompactModel
end Steps

open Filter InversionProduct Langlands.LocalFactor.CommonClosure
open ClassicalTable SignedPermutation HarmonicAnalysis CommonLeviSplitting
set_option maxHeartbeats 2000000

attribute [local instance] fieldTopology fieldValuative fieldLocal fieldMeasurable fieldBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {K : OpenSubgroup (RationalPoint E.field G.X)} {m : ℕ}
    {w : Lift (datum χ) (datum ξ)}
    {v σ : SignedPermutation m} {r : Root m}

open PairAssembly

namespace CompactModel.PositiveStep.Specialization

variable {x : PairAssembly.{u,uV} F E m} {d : Direction m} {l : List (Root m)}
    {B : ArthurLine (InversionField F E)} {g : Root m → List ShahidiGrade} {q : ℂ}
    {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {p₀ : LiftProduct a b w} {T : C.IntegralLift}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uW} ℂ (levi χ)} {X : PositiveStep C p₀ Y A v σ r}

/-- Specialize the chain with the actual self-dual measure and the inverse
Arthur scalar on the punctured regular locus. -/
theorem whittaker (N : X.Specialization T x.μ.val (fun z => (B.scalar x.lam z)⁻¹))
    (hB : B.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) (hq : q ∈ N.D)
    (hg : x.MatchesGrades d l g q)
    (chain : (X.family T x.μ.val).ChainAlong
      (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z)
      σ N.Ω N.Ωw q TorusLine.naturals) :
    w.WhittakerEquation (lineSource Y A 0) (N.normalized 0) (N.Ω 0) (N.Ωw 0) := by
  have hr : RegularValues C x d σ g N.evaluations q :=
    IntegralFamily.ChainAt.regularValues N.evaluations chain.toChainAt (X.unnormalized_eq T x.μ.val)
  exact hr.whittaker hB h hl he N.evaluations hq hg N.scaling_eventually

end CompactModel.PositiveStep.Specialization
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
