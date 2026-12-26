import Langlands.Endoscopy.GenericIntertwining.MaximalIntegral
import Langlands.Endoscopy.GenericIntertwining.EntryUniqueness

/-! # A positive path of maximal integrals and its Whittaker equations -/

noncomputable section
open Filter Topology MeasureTheory
open scoped ValuativeRel
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uW l₀ t₀ w₀

open CategoryTheory AlgebraicGeometry MeasureTheory.Measure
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

open ClassicalTable SignedPermutation HarmonicAnalysis CommonLeviSplitting

namespace CompactModel

section Steps

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {C : CompactModel i} {m : ℕ}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uW} ℂ (levi χ)}
    {U : Subgroup (RationalPoint F G.X)} {ρ : U →* ℂˣ}

/-- A nonempty path. Each comparison is made on a maximal integral, with the
intermediate functional shared by consecutive steps. -/
inductive MaximalPath (T : C.IntegralLift) (μ₀ : AdditiveHaarMeasure F)
    (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ))
    (A : SmoothRep.{0,u,uW} ℂ (levi χ)) (c : ℂ → Root m → ℂ)
    (L : ∀ z, Whittaker.functionals U ρ ((datum χ).ind (lineSource Y A z))) :
    ∀ {ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} {w : Lift (datum χ) (datum ξ)},
      IntegralFamily T μ₀ w (lineSource Y A) → SignedPermutation m → List (Root m) →
      (∀ z, Whittaker.functionals U ρ ((datum ξ).ind (w.act (lineSource Y A z)))) → Prop where
  | single {ψ ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
      {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
      {w : Lift (datum χ) (datum ξ)} {p : LiftProduct a b w} {σ : SignedPermutation m} {r : Root m}
      (X : PositiveStep C p Y A (SignedPermutation.initial m) σ r)
      (R : ∀ z, Whittaker.functionals U ρ ((datum ξ).ind (w.act (lineSource Y A z))))
      (step : ∀ᶠ q in TorusLine.naturals, ∀ᶠ z in 𝓝[≠] q,
        X.line.point z ∈ X.presentation.initial →
          T.Maximal w μ₀ (lineSource Y A z) (L z) (R z) (c z r)) :
      MaximalPath T μ₀ Y A c L (X.family T μ₀) σ [r] R
  | snoc {ψ ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
      {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
      {w : Lift (datum χ) (datum ξ)} {p : LiftProduct a b w}
      {v σ : SignedPermutation m} {r : Root m} {l : List (Root m)}
      (X : PositiveStep C p Y A v σ r)
      (M : ∀ z, Whittaker.functionals U ρ ((datum ψ).ind (a.act (lineSource Y A z))))
      (R : ∀ z, Whittaker.functionals U ρ ((datum ξ).ind (w.act (lineSource Y A z))))
      {B : IntegralFamily T μ₀ a (lineSource Y A)}
      (previous : MaximalPath T μ₀ Y A c L B v l M)
      (step : ∀ᶠ q in TorusLine.naturals, ∀ᶠ z in 𝓝[≠] q,
        X.line.point z ∈ X.presentation.initial →
          T.Maximal b μ₀ (a.act (lineSource Y A z)) (M z)
            (Whittaker.functionalsComap ((datum ξ).map (p.align (lineSource Y A z))) (R z)) (c z r)) :
      MaximalPath T μ₀ Y A c L (X.family T μ₀) σ (l ++ [r]) R

variable {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure F}
    {ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} {w : Lift (datum χ) (datum ξ)}
    {c : ℂ → Root m → ℂ} {σ : SignedPermutation m} {l : List (Root m)}
    {L : ∀ z, Whittaker.functionals U ρ ((datum χ).ind (lineSource Y A z))}
    {R : ∀ z, Whittaker.functionals U ρ ((datum ξ).ind (w.act (lineSource Y A z)))}
    {I : IntegralFamily T μ₀ w (lineSource Y A)}

theorem MaximalPath.chain (path : MaximalPath T μ₀ Y A c L I σ l R) :
    ∀ᶠ q in TorusLine.naturals, I.ChainAlong c σ L R q TorusLine.naturals := by
  induction path with
  | single X R step => exact X.single_convergent step
  | snoc X M R _ step ih => exact X.snoc_convergent ih step

theorem MaximalPath.word (path : MaximalPath T μ₀ Y A c L I σ l R) :
    l.Nodup ∧ l.toFinset = inversions σ := by
  induction path with
  | single X R step => simp [X.move.inversions_eq.1, inversions_initial]
  | snoc X M R _ step ih =>
    have h := X.move.inversions_eq
    constructor
    · rw [List.nodup_append]
      refine ⟨ih.1, by simp, ?_⟩
      intro j hj k hj' hkj
      rw [List.mem_singleton] at hj'
      apply h.2
      rw [← ih.2, ← hj', ← hkj]
      exact List.mem_toFinset.mpr hj
    · simp [ih.2, h.1]

end Steps

open InversionProduct Langlands.LocalFactor.CommonClosure PairAssembly
open QuotientIntegration WeylProductCoordinates

attribute [local instance] fieldTopology fieldValuative fieldLocal fieldMeasurable fieldBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {m : ℕ} {w : Lift (datum χ) (datum ξ)}
    {v σ : SignedPermutation m} {r : Root m}
    {x : PairAssembly.{u,uV} F E m} {d : Direction m} {l : List (Root m)}
    {g : Root m → List ShahidiGrade}
    {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {p₀ : LiftProduct a b w} {T : C.IntegralLift}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uW} ℂ (levi χ)} {X : PositiveStep C p₀ Y A v σ r}
    {K₀ : Type l₀} [Field K₀] {BIdx : Type t₀} [Fintype BIdx] {SIdx : Type w₀}

namespace PositiveStep

/-- An ordinary framed comparison with only maximal integral inputs along
the path. The word and the common comparison point are obtained in the proof. -/
theorem framed_value_of_path (W : x.WeylWeights w d l K₀ BIdx SIdx)
    {L : ∀ z, SameLeviFamily (datum χ).M (lineSource Y A z)}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)}
    (hν : ∀ j : w.pullback.N, MeasurePreserving (rightTranslate w.leviKernel j) ν ν)
    (hm : ν (w.leviPatch C.K.toSubgroup) = x.μ.val.measure (𝒪[E.field] : Set E.field) ^ inversionDimension w)
    (hL : (datum χ).toLevi.MeromorphicEntry w.pullback C.K.toSubgroup (lineSource Y A)
      (fun z => L z (datum χ).toLevi w.pullback))
    {s : ℂ} (hi : ∃ᶠ z in 𝓝[≠] s, z ∈ (X.family T x.μ.val).start ∧
      (datum χ).toLevi.Realizes w.pullback (lineSource Y A z) ν (L z (datum χ).toLevi w.pullback))
    (y : w.JacquetLine C.K.toSubgroup (lineSource Y A)) (hY : Y.point 0 = 1)
    (h : x.Transport σ)
    (hg : ∃ᶠ q in TorusLine.naturals, q ∈ y.S ∧ x.MatchesGrades d l g q)
    (path : MaximalPath T x.μ.val Y A
      (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z) y.Ω
      (X.family T x.μ.val) σ l y.Ωw)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue C.K.toSubgroup
      (parabolicsWithLevi W.std (datum χ).M) (lineSource Y A) L W.normalizer 0 R) :
    let R := SameLeviFamily.normalizedValue C.K.toSubgroup (parabolicsWithLevi W.std (datum χ).M)
      (lineSource Y A) L W.normalizer 0
    let Z := value y R W.base hY
    w.WhittakerEquation A.representation
      (w.normalizedOperator A.representation (R.reindex (lineSource_zero hY)) W.base)
      Z.source Z.target := by
  obtain ⟨q, ⟨hq, hgrades⟩, hchain⟩ := (hg.and_eventually path.chain).exists
  obtain ⟨hl, he⟩ := path.word
  exact framed_value_of_integral W hν hm hL hi y hY h hl he hq hgrades hchain hex

/-- In the exceptional case the maximal integrals are computed on the
residual path, while the self-lift supplies the normalized value. -/
theorem framed_exceptional_of_path {u₀ : Lift (datum ξ) (datum ξ)}
    (W : x.WeylWeights u₀ d l K₀ BIdx SIdx)
    (ε : Conjugator (datum ξ) (datum χ)) (hε : moved ξ ε.rep = χ) (hK : ε.rep ∈ C.K)
    (π : ℂ → Representation ℂ (datum ξ).M A)
    (hπ : ∀ z, lineSource Y A z = ε.toLift.act (π z))
    {p₁ : LiftProduct a b (ε.residual u₀)} {X : PositiveStep C p₁ Y A v σ r}
    {L : ∀ z, SameLeviFamily (datum ξ).M (π z)}
    [MeasurableSpace u₀.domain] [BorelSpace u₀.domain]
    [MeasurableSpace (WeylQuotient (datum ξ).N u₀.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum ξ).N u₀.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum ξ).N u₀.pullback.N 1)}
    (hν : ∀ j : u₀.pullback.N, MeasurePreserving (rightTranslate u₀.leviKernel j) ν ν)
    (hm : ν (u₀.leviPatch C.K.toSubgroup) = x.μ.val.measure (𝒪[E.field] : Set E.field) ^ inversionDimension u₀)
    (hL : (datum ξ).toLevi.MeromorphicEntry u₀.pullback C.K.toSubgroup π
      (fun z => L z (datum ξ).toLevi u₀.pullback))
    {s : ℂ} (hi : ∃ᶠ z in 𝓝[≠] s, z ∈ (X.family T x.μ.val).start ∧
      (datum ξ).toLevi.Realizes u₀.pullback (π z) ν (L z (datum ξ).toLevi u₀.pullback))
    (y : (ε.residual u₀).JacquetLine C.K.toSubgroup (lineSource Y A)) (h : x.Transport σ)
    (hg : ∃ᶠ q in TorusLine.naturals, q ∈ y.S ∧ x.MatchesGrades d l g q)
    (path : MaximalPath T x.μ.val Y A
      (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z) y.Ω
      (X.family T x.μ.val) σ l y.Ωw)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue C.K.toSubgroup
      (parabolicsWithLevi W.std (datum ξ).M) π L W.normalizer 0 R) :
    let Z := FiberValue.reindex (w := ε.residual u₀) (ρ := y.ρ) (π := lineSource Y A 0)
      ⟨X.unnormalized T x.μ.val 0, y.Ω 0, y.Ωw 0⟩ (hπ 0)
    let R := SameLeviFamily.normalizedValue C.K.toSubgroup (parabolicsWithLevi W.std (datum ξ).M)
      π L W.normalizer 0
    u₀.ExceptionalEquation ε (π 0) (u₀.normalizedOperator (π 0) R W.base) Z.source
      (ε.target u₀ (π 0) Z.target) := by
  obtain ⟨q, ⟨hq, hgrades⟩, hchain⟩ := (hg.and_eventually path.chain).exists
  obtain ⟨hl, he⟩ := path.word
  exact framed_exceptional_of_integral W ε hε hK π hπ hν hm hL hi y h hl he hq hgrades hchain hex

end PositiveStep
end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
