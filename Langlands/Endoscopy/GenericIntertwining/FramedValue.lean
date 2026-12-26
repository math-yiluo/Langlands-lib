import Langlands.Endoscopy.GenericIntertwining.WeightGrades
import Langlands.Endoscopy.GenericIntertwining.ExceptionalValue

/-! # Whittaker comparison with the classical normalizing factor -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ClassicalFold ClassicalPinned ArthurNormalization Aubert.General
open CoTempered.WeylInversions (move)
open RelativeInversions PadicClassical Filter InversionProduct SignedPermutation ClassicalTable
open scoped Classical _root_.Topology

universe u uV uW g₀ l₀ t₀ w₀

namespace PairAssembly

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {H : Type g₀} [Group H] [TopologicalSpace H] {D D' : Parabolic H}

/-- Frame and dual weights for the original lift. The ordered steps may be
those of a residual chain, provided the two lists of inversions match as
specified by `fields`, `order` and `grades`. -/
structure WeylWeights (x : PairAssembly.{u,uV} F E m) (w : Lift D D')
    (d : Direction m) (l : List (Root m)) (K : Type l₀) [Field K]
    (ι : Type t₀) [Fintype ι] (η : Type w₀) where
  kind : Kind
  n : ℕ
  std : η → Parabolic H
  frame : Frame kind n K H
  source : D ∈ Set.range std
  target : D' ∈ Set.range std
  faithful : frame.Faithful
  L : Levi kind n
  M : Levi kind n
  a : Signed n
  standard : M.Standard
  relative : L.Relative M a
  matrix_eq : frame.read w.rep = matrix kind K a
  source_weights : nilradicalWeights frame L D.P = positiveWeights L
  target_weights : nilradicalWeights frame M D'.P = positiveWeights M
  partition : WeightPartition std D.M frame L
  Φ : GeometricFrobenius F E
  ω : weilSubgroup F E
  neg : reciprocityUnits F x.e E ω = -1
  S : Splitting F E x.ψ
  wt : ι → Lattice n
  direction : ι → ℂ
  pair : Weight n → Pair.{u,uV} F E
  cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous
  parts : Root m → List (Weight n)
  order : (inverted (positiveWeights L) (positiveWeights M) (move a)).toList.Perm (l.flatMap parts)
  grades : ∀ r ∈ l, x.Groups pair (fun β z => blockExponent wt β direction * z) d r (parts r)
  fields : ((inverted (labels L) (labels M) a.act).toList.map fun j =>
    rootFields (S.root x.μ (shape L j))).Perm (l.flatMap fun r => (x.line d r).roots)

namespace WeylWeights

variable {x : PairAssembly.{u,uV} F E m} {w : Lift D D'} {d : Direction m} {l : List (Root m)}
    {K : Type l₀} [Field K] {ι : Type t₀} [Fintype ι] {η : Type w₀}
    (W : x.WeylWeights w d l K ι η)

def constants : Constants.{u,uV} F E x.ψ := ⟨x.e, x.ε, x.system, x.μ, W.Φ, W.ω, W.neg⟩

def twist (z : ℂ) (i : ι) := W.direction i * z

def line := weightLine W.constants W.L W.M W.S W.pair W.cont W.a W.wt W.twist

def normalizer (z : ℂ) := normalizingFactor W.std D.M W.constants.conventions
  (frameWeightData W.frame W.L W.wt W.pair W.cont) (W.twist z)

def correction (z : ℂ) : ℂ := arrowAt W.constants W.L W.M W.S W.pair W.cont W.a W.wt (W.twist z)

def base : ℂˣ := arrow W.constants W.L W.M W.S W.pair W.cont W.a

theorem correction_zero : W.correction 0 = W.base := by
  have h : W.twist 0 = 0 := funext fun i => mul_zero _
  rw [correction, h, arrowAt_zero, base]

theorem analytic : AnalyticAt ℂ W.correction 0 :=
  arrowAt_analytic W.constants W.L W.M W.S W.pair W.cont W.a W.wt W.twist 0
    (fun _ => analyticAt_const.mul analyticAt_id)

theorem normalization [NonarchimedeanGroup H] : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    W.correction z * (W.normalizer z D.toLevi w.pullback)⁻¹ = (W.line.scalar x.lam z)⁻¹ :=
  Eventually.of_forall (weightLine_normalization W.constants x.ν W.L W.M W.S W.pair W.cont
    W.a W.wt W.twist W.std W.frame w W.source W.target W.faithful W.standard W.relative
    W.matrix_eq W.source_weights W.target_weights W.partition)

theorem decomposes : W.line.Decomposes l (x.line d) := by
  refine x.decomposes_weightLine W.Φ W.ω W.neg W.L W.M W.S W.pair W.cont W.a W.wt
    W.twist W.parts W.order ?_ W.fields
  have h : (fun β z => blockExponent W.wt β (W.twist z)) =
      (fun β z => blockExponent W.wt β W.direction * z) := by
    funext β z
    simp only [blockExponent, twist, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [h]
  exact W.grades

end WeylWeights
end PairAssembly
end Langlands.Endoscopy.GenericIntertwining

open Filter
open scoped ValuativeRel
set_option maxHeartbeats 500000

set_option maxRecDepth 4096
set_option quotPrecheck false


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

open Filter InversionProduct Langlands.LocalFactor.CommonClosure
open ClassicalTable SignedPermutation HarmonicAnalysis CommonLeviSplitting
set_option maxHeartbeats 2000000

attribute [local instance] fieldTopology fieldValuative fieldLocal fieldMeasurable fieldBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {m : ℕ}
    {w : Lift (datum χ) (datum ξ)}
    {v σ : SignedPermutation m} {r : Root m}

open PairAssembly

namespace CompactModel.PositiveStep

variable {x : PairAssembly.{u,uV} F E m} {d : Direction m} {l : List (Root m)}
    {g : Root m → List ShahidiGrade} {q : ℂ}
    {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {p₀ : LiftProduct a b w} {T : C.IntegralLift}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uW} ℂ (levi χ)} {X : PositiveStep C p₀ Y A v σ r}
    {K₀ : Type l₀} [Field K₀] {BIdx : Type t₀} [Fintype BIdx] {SIdx : Type w₀}

section Ordinary

variable {L : ∀ z, SameLeviFamily (datum χ).M (lineSource Y A z)}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)}

/-- The ordinary equation with the same-Levi factor of the framed arrow
and the weight multiplier at the untwisted point. -/
theorem framed_value (W : x.WeylWeights w d l K₀ BIdx SIdx)
    (H : (X.family T x.μ.val).LeviPresentation (parabolicsWithLevi W.std (datum χ).M) L ν)
    (y : w.JacquetLine C.K.toSubgroup (lineSource Y A)) (hY : Y.point 0 = 1)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hq : q ∈ y.S)
    (hg : x.MatchesGrades d l g q)
    (chain : (X.family T x.μ.val).ChainAlong
      (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z)
      σ y.Ω y.Ωw q TorusLine.naturals)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue C.K.toSubgroup
      (parabolicsWithLevi W.std (datum χ).M) (lineSource Y A) L W.normalizer 0 R) :
    let R := SameLeviFamily.normalizedValue C.K.toSubgroup (parabolicsWithLevi W.std (datum χ).M)
      (lineSource Y A) L W.normalizer 0
    let Z := value y R W.base hY
    w.WhittakerEquation A.representation
      (w.normalizedOperator A.representation (R.reindex (lineSource_zero hY)) W.base)
      Z.source Z.target := by
  rw [← W.correction_zero]
  exact normalized_value H y hY W.decomposes h hl he hq hg chain hex W.analytic W.normalization

end Ordinary

variable {u₀ : Lift (datum ξ) (datum ξ)}
    [MeasurableSpace u₀.domain] [BorelSpace u₀.domain]
    [MeasurableSpace (WeylQuotient (datum ξ).N u₀.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum ξ).N u₀.pullback.N 1)}

/-- Use the frame of the original self-lift and the operator chain for
its residual representative. -/
theorem framed_exceptional (W : x.WeylWeights u₀ d l K₀ BIdx SIdx)
    (ε : Conjugator (datum ξ) (datum χ)) (hε : moved ξ ε.rep = χ) (hK : ε.rep ∈ C.K)
    (π : ℂ → Representation ℂ (datum ξ).M A)
    (hπ : ∀ z, lineSource Y A z = ε.toLift.act (π z))
    {p₁ : LiftProduct a b (ε.residual u₀)} {X : PositiveStep C p₁ Y A v σ r}
    {L : ∀ z, SameLeviFamily (datum ξ).M (π z)}
    (H : (IntegralFamily.fromResidual ε u₀ (X.family T x.μ.val) hε hK hπ).LeviPresentation
      (parabolicsWithLevi W.std (datum ξ).M) L ν)
    (y : (ε.residual u₀).JacquetLine C.K.toSubgroup (lineSource Y A)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) (hq : q ∈ y.S)
    (hg : x.MatchesGrades d l g q)
    (chain : (X.family T x.μ.val).ChainAlong
      (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z)
      σ y.Ω y.Ωw q TorusLine.naturals)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue C.K.toSubgroup
      (parabolicsWithLevi W.std (datum ξ).M) π L W.normalizer 0 R) :
    let Z := FiberValue.reindex (w := ε.residual u₀) (ρ := y.ρ) (π := lineSource Y A 0)
      ⟨X.unnormalized T x.μ.val 0, y.Ω 0, y.Ωw 0⟩ (hπ 0)
    let R := SameLeviFamily.normalizedValue C.K.toSubgroup (parabolicsWithLevi W.std (datum ξ).M)
      π L W.normalizer 0
    u₀.ExceptionalEquation ε (π 0) (u₀.normalizedOperator (π 0) R W.base) Z.source
      (ε.target u₀ (π 0) Z.target) := by
  rw [← W.correction_zero]
  exact exceptional_value ε hε hK π hπ H y W.decomposes h hl he hq hg chain hex
    W.analytic W.normalization

end CompactModel.PositiveStep
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
