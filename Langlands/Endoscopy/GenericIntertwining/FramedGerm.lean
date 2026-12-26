import Langlands.Endoscopy.GenericIntertwining.EntrySpecialization

/-! # The two framed equations from the germ at zero -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

open RationalWeyl

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D E : Parabolic H}

/-- Align the residual input, translate the operator to the original source
and undo the Weyl translation on its output. -/
def Conjugator.alignedEntry (ε : Conjugator D E) (w : Lift D D)
    (π : Representation ℂ D.M V) {τ : Representation ℂ E.M V} (h : τ = ε.toLift.act π)
    (J : (E.ind τ).IntertwiningMap (D.ind ((ε.residual w).act τ))) :
    (D.ind π).IntertwiningMap (w.pullback.toParabolic.ind π) := by
  subst τ
  exact w.toLeviIntegral (ε.translate w π J)

variable [MeasurableSpace H] {K : Subgroup H} {π : ℂ → Representation ℂ D.M V}
    {τ : ℂ → Representation ℂ E.M V}
    {S : Set (LeviParabolic D.M)} {L : ∀ z, SameLeviFamily D.M (π z)}
    {r : ℂ → LeviParabolic D.M → LeviParabolic D.M → ℂ}
    {R : SameLeviFamily D.M (π 0)} {κ c a : ℂ → ℂ} {s : ℂ}

/-- The residual family can use its own parameterization of the action. -/
theorem Conjugator.exceptional_of_aligned (ε : Conjugator D E) (w : Lift D D)
    (hε : ε.rep ∈ K) (hi : ∀ g : H, ∃ (p : D.P) (k : K), g = p.val * k.val)
    (hπ : ∀ z, τ z = ε.toLift.act (π z))
    {J : ∀ z, (E.ind (τ z)).IntertwiningMap (D.ind ((ε.residual w).act (τ z)))}
    (y : (ε.residual w).JacquetLine K τ)
    (hw : (ε.residual w).rep ∈ K) (h₁ : D.toLevi ∈ S) (h₂ : w.pullback ∈ S)
    (hL : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      L z D.toLevi w.pullback = ε.alignedEntry w (π z) (hπ z) (J z))
    (hs : s ∈ y.S) (hc : MeromorphicOn c y.S)
    (he : ∃ᶠ z in 𝓝[≠] s, ∀ f : E.sections (τ z),
      c z * (y.Ωw z).val (J z f) = (y.Ω z).val f)
    (hm : ∀ f : ∀ z, E.sections (τ z), Flat E K τ f →
      MeromorphicOn (fun z => (y.Ωw z).val (J z (f z))) y.S)
    (hp : Tendsto (c * a) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hR : SameLeviFamily.IsNormalizedValue K S π L r 0 R)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z * (κ z * (r z D.toLevi w.pullback)⁻¹) = 1) :
    let Z := FiberValue.reindex (w := ε.residual w) (ρ := y.ρ) (π := τ 0)
      ⟨J 0, y.Ω 0, y.Ωw 0⟩ (hπ 0)
    w.ExceptionalEquation ε (π 0) (w.normalizedOperator (π 0) R (κ 0))
      Z.source (ε.target w (π 0) Z.target) := by
  have e : τ = fun z => ε.toLift.act (π z) := funext hπ
  subst τ
  exact ε.exceptional_of_entry w hε hi y hw h₁ h₂ hL hs hc he hm hp hR hκ hr

end Langlands.Endoscopy.GenericIntertwining

open scoped ValuativeRel
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uW l₀ t₀ w₀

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

open InversionProduct Langlands.LocalFactor.CommonClosure
open ClassicalTable SignedPermutation HarmonicAnalysis CommonLeviSplitting

attribute [local instance] fieldTopology fieldValuative fieldLocal fieldMeasurable fieldBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {m : ℕ} {w : Lift (datum χ) (datum ξ)}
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

/-- The scalar needed in the limit argument for either framed equation. -/
theorem framed_cancellation {α β : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {u₀ : Lift (datum α) (datum β)} (W : x.WeylWeights u₀ d l K₀ BIdx SIdx) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), x.factors.table.normalizer d l z *
      (W.correction z * (W.normalizer z (datum α).toLevi u₀.pullback)⁻¹) = 1 := by
  have red := x.reduction d W.decomposes
  filter_upwards [red.scalar, red.scalar_ne, W.normalization] with z hz hn hs
  rw [hs, ← hz, mul_inv_cancel₀ hn]

/-- Only the germ of the calculated entry is required of the same-Levi family. -/
theorem framed_value_of_germ (W : x.WeylWeights w d l K₀ BIdx SIdx)
    {L : ∀ z, SameLeviFamily (datum χ).M (lineSource Y A z)}
    (hL : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L z (datum χ).toLevi w.pullback = X.leviEntry T x.μ.val z)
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
  obtain ⟨h₁, h₂⟩ := framed_membership w W.source W.target
  have hc : MeromorphicOn (fun z => (x.factors.table.coefficients d l z).prod) y.S := by
    rw [← x.factors.table.coefficient_eq]
    exact (x.factors.table.product d l).coefficient_meromorphic y.S
  have h₀ := y.whittaker_of_entry (J := X.unnormalized T x.μ.val) X.hw h₁ h₂ hL hq hc
    (chain_coefficient y hl he chain.toChainAt hg.coefficients (X.unnormalized_eq T x.μ.val))
    (X.jacquet_meromorphic T x.μ.val y) (x.factors.table.limit d h.stable hl he)
    (SameLeviFamily.isNormalizedValue_choice hex) W.analytic (framed_cancellation W)
  let R := SameLeviFamily.normalizedValue C.K.toSubgroup (parabolicsWithLevi W.std (datum χ).M)
    (lineSource Y A) L W.normalizer 0
  have heq : (value y R (W.correction 0) hY).Equation :=
    FiberValue.reindex_equation
      ⟨w.normalizedOperator (lineSource Y A 0) R (W.correction 0), y.Ω 0, y.Ωw 0⟩
      (lineSource_zero hY) h₀
  unfold FiberValue.Equation at heq
  rw [value_operator] at heq
  exact heq

/-- For the exceptional self-lift the germ is calculated by aligning the action
and translating the residual operator. -/
theorem framed_exceptional_of_germ {u₀ : Lift (datum ξ) (datum ξ)}
    (W : x.WeylWeights u₀ d l K₀ BIdx SIdx)
    (ε : Conjugator (datum ξ) (datum χ)) (hK : ε.rep ∈ C.K)
    (π : ℂ → Representation ℂ (datum ξ).M A)
    (hπ : ∀ z, lineSource Y A z = ε.toLift.act (π z))
    {p₁ : LiftProduct a b (ε.residual u₀)} {X : PositiveStep C p₁ Y A v σ r}
    {L : ∀ z, SameLeviFamily (datum ξ).M (π z)}
    (hL : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L z (datum ξ).toLevi u₀.pullback =
      ε.alignedEntry u₀ (π z) (hπ z) (X.unnormalized T x.μ.val z))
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
  obtain ⟨h₁, h₂⟩ := framed_membership u₀ W.source W.target
  have hc : MeromorphicOn (fun z => (x.factors.table.coefficients d l z).prod) y.S := by
    rw [← x.factors.table.coefficient_eq]
    exact (x.factors.table.product d l).coefficient_meromorphic y.S
  exact ε.exceptional_of_aligned u₀ hK (C.iwasawa ξ) hπ (J := X.unnormalized T x.μ.val)
    y X.hw h₁ h₂ hL hq hc
    (chain_coefficient y hl he chain.toChainAt hg.coefficients (X.unnormalized_eq T x.μ.val))
    (X.jacquet_meromorphic T x.μ.val y) (x.factors.table.limit d h.stable hl he)
    (SameLeviFamily.isNormalizedValue_choice hex) W.analytic (framed_cancellation W)

end CompactModel.PositiveStep
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
