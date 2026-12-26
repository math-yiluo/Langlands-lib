import Langlands.Endoscopy.GenericIntertwining.PositiveValue
import Langlands.Endoscopy.GenericIntertwining.TranslatedJacquet

/-! # Canonical normalized self-lift from the positive residual chain -/

noncomputable section

open Filter
open scoped ValuativeRel
set_option maxHeartbeats 500000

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

namespace CompactModel.PositiveStep

variable {x : PairAssembly.{u,uV} F E m} {d : Direction m} {l : List (Root m)}
    {B : ArthurLine (InversionField F E)} {g : Root m → List ShahidiGrade} {q : ℂ}
    {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {p₀ : LiftProduct a b w} {T : C.IntegralLift}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uW} ℂ (levi χ)} {X : PositiveStep C p₀ Y A v σ r}

/-- Agreement of ordered root coefficients with the analytic list on the
punctured germ at the chain parameter. -/
def OrderedCoefficients (l : List (Root m)) (c : ℂ → Root m → ℂ) (q : ℂ)
    (t : ℂ → List ℂ) : Prop :=
  (fun z => l.map (c z)) =ᶠ[𝓝[≠] q] t

/-- The chain supplies the unnormalized coefficient on a punctured set.
Neither the normalized residual operator nor a residual scalar is needed. -/
theorem chain_coefficient {V : Type uW} [AddCommGroup V] [Module ℂ V]
    {π : ℂ → Representation ℂ (datum χ).M V}
    {μ₀ : AdditiveHaarMeasure E.field} {I : IntegralFamily T μ₀ w π}
    {J : ∀ z, ((datum χ).ind (π z)).IntertwiningMap ((datum ξ).ind (w.act (π z)))}
    {c : ℂ → Root m → ℂ} {t : ℂ → List ℂ}
    (y : w.JacquetLine C.K.toSubgroup π)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (chain : I.ChainAt c σ y.Ω y.Ωw q)
    (hg : OrderedCoefficients l c q t)
    (hJ : ∀ z (hz : I.domain z), J z = I.J z hz) :
    ∃ᶠ z in 𝓝[≠] q, ∀ f : (datum χ).sections (π z),
      (t z).prod * (y.Ωw z).val (J z f) = (y.Ω z).val f := by
  have hr : ∃ᶠ z in 𝓝[≠] q, RegularChain C μ₀ (c z) y.ρ V σ
      (w := w) ⟨π z, J z, y.Ω z, y.Ωw z⟩ := by
    apply chain.chain.frequently.mono
    rintro z ⟨hz, path⟩
    rw [hJ z hz]
    exact path
  unfold OrderedCoefficients at hg
  refine (hr.and_eventually hg).mono ?_
  rintro z ⟨path, h⟩
  rw [← h]
  exact fun f => path.ordered hl he f

variable {u₀ : Lift (datum ξ) (datum ξ)}
    {S₀ : Set (LeviParabolic (datum ξ).M)}
    [MeasurableSpace u₀.domain] [BorelSpace u₀.domain]
    [MeasurableSpace (WeylQuotient (datum ξ).N u₀.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum ξ).N u₀.pullback.N 1)}
    {r₀ : ℂ → LeviParabolic (datum ξ).M → LeviParabolic (datum ξ).M → ℂ}
    {κ : ℂ → ℂ}

/-- The exceptional equation with the canonical same-Levi normalized value
for the original lift. Its inverse Arthur scalar is matched to the original
same-Levi correction and normalizer on the punctured line. -/
theorem exceptional_value (ε : Conjugator (datum ξ) (datum χ))
    (hε : moved ξ ε.rep = χ) (hK : ε.rep ∈ C.K)
    (π : ℂ → Representation ℂ (datum ξ).M A)
    (hπ : ∀ z, lineSource Y A z = ε.toLift.act (π z))
    {p₁ : LiftProduct a b (ε.residual u₀)} {X : PositiveStep C p₁ Y A v σ r}
    {L : ∀ z, SameLeviFamily (datum ξ).M (π z)}
    (H : (IntegralFamily.fromResidual ε u₀ (X.family T x.μ.val) hε hK hπ).LeviPresentation S₀ L ν)
    (y : (ε.residual u₀).JacquetLine C.K.toSubgroup (lineSource Y A))
    (hB : B.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) (hq : q ∈ y.S)
    (hg : x.MatchesGrades d l g q)
    (chain : (X.family T x.μ.val).ChainAlong
      (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z)
      σ y.Ω y.Ωw q TorusLine.naturals)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue C.K.toSubgroup S₀ π L r₀ 0 R)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      κ z * (r₀ z (datum ξ).toLevi u₀.pullback)⁻¹ = (B.scalar x.lam z)⁻¹) :
    let Z := FiberValue.reindex (w := ε.residual u₀) (ρ := y.ρ) (π := lineSource Y A 0)
      ⟨X.unnormalized T x.μ.val 0, y.Ω 0, y.Ωw 0⟩ (hπ 0)
    let R := SameLeviFamily.normalizedValue C.K.toSubgroup S₀ π L r₀ 0
    u₀.ExceptionalEquation ε (π 0) (u₀.normalizedOperator (π 0) R (κ 0)) Z.source
      (ε.target u₀ (π 0) Z.target) := by
  have hc : MeromorphicOn (fun z => (x.factors.table.coefficients d l z).prod) y.S := by
    rw [← x.factors.table.coefficient_eq]
    exact (x.factors.table.product d l).coefficient_meromorphic y.S
  refine IntegralFamily.exceptional_of_coefficient ε hε hK hπ H y hq hc
    (chain_coefficient y hl he chain.toChainAt hg.coefficients (X.unnormalized_eq T x.μ.val))
    (x.factors.table.limit d h.stable hl he)
    (X.unnormalized_eq T x.μ.val) (X.jacquet_meromorphic T x.μ.val y) (X.regular 0)
    (SameLeviFamily.isNormalizedValue_choice hex) hκ ?_
  have red := x.reduction d hB
  filter_upwards [red.scalar, red.scalar_ne, hr] with z hz hn hs
  rw [hs, ← hz, mul_inv_cancel₀ hn]

end CompactModel.PositiveStep
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
