import Langlands.Endoscopy.GenericIntertwining.LeviSpecialization
import Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue

/-! # Same-Levi normalized values on a positive source line -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

section General

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type*} [AddCommGroup V] [Module ℂ V] {M : Subgroup H}
    {π : ℂ → Representation ℂ M V} {K : Subgroup H} {S : Set (LeviParabolic M)}
    {L : ∀ z, SameLeviFamily M (π z)} {r : ℂ → LeviParabolic M → LeviParabolic M → ℂ}

/-- When a normalized value exists, the canonical choice is itself a value.
Extension by zero does not affect any pair occurring in the definition. -/
theorem SameLeviFamily.isNormalizedValue_choice
    (h : ∃ R, SameLeviFamily.IsNormalizedValue K S π L r 0 R) :
    SameLeviFamily.IsNormalizedValue K S π L r 0
      (SameLeviFamily.normalizedValue K S π L r 0) := by
  classical
  unfold SameLeviFamily.normalizedValue
  rw [dite_eq_left h]
  obtain ⟨B, ha, hb, rest⟩ := h.choose_spec
  refine ⟨B, ha, ?_, rest⟩
  intro Q hQ Q' hQ'
  rw [hb Q hQ Q' hQ', SameLeviFamily.extendByZero, ite_eq_left ⟨hQ, hQ'⟩]

end General
end Langlands.Endoscopy.GenericIntertwining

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

/-- The Jacquet evaluation of the continued total integral is meromorphic
on the Jacquet domain, without a separate hypothesis at singular parameters. -/
theorem jacquet_meromorphic (y : w.JacquetLine C.K.toSubgroup (lineSource Y A))
    (f : ∀ z, (datum χ).sections (lineSource Y A z)) (hf : Flat (datum χ) C.K.toSubgroup
      (lineSource Y A) f) :
    MeromorphicOn (fun z => (y.Ωw z).val (X.unnormalized T μ₀ z (f z))) y.S :=
  X.presentation.total_meromorphic p X.line X.equiv (atLiftEquiv_constant Y A a X.centralizer)
    μ₀ (X.presentation.initial_regular X.converges.exists.choose_spec) X.ha X.hb X.hw
    (fun z => (y.Ωw z).val) (fun g hg => (y.target.analytic g hg).meromorphicOn)
    (X.unnormalized T μ₀) (X.unnormalized_eq T μ₀) f hf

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

namespace CompactModel.PositiveStep

variable {x : PairAssembly.{u,uV} F E m} {d : Direction m} {l : List (Root m)}
    {B : ArthurLine (InversionField F E)} {g : Root m → List ShahidiGrade} {q : ℂ}
    {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {p₀ : LiftProduct a b w} {T : C.IntegralLift}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uW} ℂ (levi χ)} {X : PositiveStep C p₀ Y A v σ r}

/-- The normalized operator at the original action and the Jacquet functionals,
transported together from the trivial twist. -/
def value (y : w.JacquetLine C.K.toSubgroup (lineSource Y A))
    (R : SameLeviFamily (datum χ).M (lineSource Y A 0)) (c : ℂ) (hY : Y.point 0 = 1) :
    FiberValue w y.ρ A.representation :=
  FiberValue.reindex ⟨w.normalizedOperator (lineSource Y A 0) R c, y.Ω 0, y.Ωw 0⟩
    (lineSource_zero hY)

theorem value_operator (y : w.JacquetLine C.K.toSubgroup (lineSource Y A))
    (R : SameLeviFamily (datum χ).M (lineSource Y A 0)) (c : ℂ) (hY : Y.point 0 = 1) :
    (value y R c hY).R = w.normalizedOperator A.representation (R.reindex (lineSource_zero hY)) c :=
  FiberValue.reindex_normalized ⟨w.normalizedOperator (lineSource Y A 0) R c, y.Ω 0, y.Ωw 0⟩
    (lineSource_zero hY) R c rfl

variable {S₀ : Set (LeviParabolic (datum χ).M)}
    {L : ∀ z, SameLeviFamily (datum χ).M (lineSource Y A z)}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)}
    {r₀ : ℂ → LeviParabolic (datum χ).M → LeviParabolic (datum χ).M → ℂ}
    {κ : ℂ → ℂ}

/-- Positive convergence supplies the regular domain and meromorphy needed to
specialize the canonical normalized value. -/
theorem normalized_value (H : (X.family T x.μ.val).LeviPresentation S₀ L ν)
    (y : w.JacquetLine C.K.toSubgroup (lineSource Y A)) (hY : Y.point 0 = 1)
    (hB : B.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) (hq : q ∈ y.S)
    (hg : x.MatchesGrades d l g q)
    (chain : (X.family T x.μ.val).ChainAlong
      (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z)
      σ y.Ω y.Ωw q TorusLine.naturals)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue C.K.toSubgroup S₀ (lineSource Y A) L r₀ 0 R)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      κ z * (r₀ z (datum χ).toLevi w.pullback)⁻¹ = (B.scalar x.lam z)⁻¹) :
    let R := SameLeviFamily.normalizedValue C.K.toSubgroup S₀ (lineSource Y A) L r₀ 0
    let Z := value y R (κ 0) hY
    w.WhittakerEquation A.representation
      (w.normalizedOperator A.representation (R.reindex (lineSource_zero hY)) (κ 0))
      Z.source Z.target := by
  let R := SameLeviFamily.normalizedValue C.K.toSubgroup S₀ (lineSource Y A) L r₀ 0
  have h₀ := H.whittaker y hB h hl he hq hg chain.toChainAt (X.unnormalized_eq T x.μ.val)
    (X.jacquet_meromorphic T x.μ.val y) (X.regular 0)
    (SameLeviFamily.isNormalizedValue_choice hex) hκ hr
  have heq : (value y R (κ 0) hY).Equation :=
    FiberValue.reindex_equation ⟨w.normalizedOperator (lineSource Y A 0) R (κ 0), y.Ω 0, y.Ωw 0⟩
      (lineSource_zero hY) h₀
  unfold FiberValue.Equation at heq
  rw [value_operator] at heq
  exact heq

end CompactModel.PositiveStep
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
