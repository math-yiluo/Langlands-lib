import Langlands.Endoscopy.GenericIntertwining.PositiveExceptional

/-! # Translation of normalized Weyl operators in the exceptional comparison -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {D E F : Parabolic G}

namespace Conjugator

variable (ε : Conjugator D F) (w : Lift D E) (π : Representation ℂ D.M V)
    (R : SameLeviFamily D.M π) (R' : SameLeviFamily F.M (ε.toLift.act π))

/-- Only the square for the source and the pullback of the target is needed. -/
def Square : Prop :=
  ((ε.factor w).transports_pullback.left π 1).comp (R D.toLevi w.pullback) =
    (R' F.toLevi (ε.residual w).pullback).comp (ε.left π).toIntertwiningMap

theorem square_of_conjugates (h : SameLeviFamily.Conjugates ε.toLift R R') :
    ε.Square w π R R' := by
  have t : ε.toLift.Transports D.toLevi F.toLevi := ⟨ε.parabolic, ε.radical⟩
  have ht : t.left π 1 = (ε.left π).toIntertwiningMap := by
    unfold Lift.Transports.left
    rw [one_smul]
    rfl
  have H := h D.toLevi w.pullback F.toLevi (ε.residual w).pullback t
    (ε.factor w).transports_pullback
  rw [ht] at H
  exact H

/-- For the exact residual representative the two left translations cancel
on the intermediate model. The scalar is unchanged. -/
theorem translate_normalizedOperator (h : ε.Square w π R R') (κ : ℂ) :
    ε.translate w π ((ε.residual w).normalizedOperator (ε.toLift.act π) R' κ) =
      w.normalizedOperator π R κ := by
  apply DFunLike.ext
  intro f
  have hc : (ε.factor w).transports_pullback.left π 1 (R D.toLevi w.pullback f) =
      R' F.toLevi (ε.residual w).pullback (ε.left π f) := DFunLike.congr_fun h f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change E.eval (w.act π) (ε.translate w π _ f) g =
    E.eval (w.act π) (w.normalizedOperator π R κ f) g
  rw [translate_eval]
  change κ • (ε.residual w).pullback.toParabolic.eval (ε.toLift.act π)
      (R' F.toLevi (ε.residual w).pullback (ε.left π f)) ((ε.residual w).rep⁻¹ * g) =
    κ • w.pullback.toParabolic.eval π (R D.toLevi w.pullback f) (w.rep⁻¹ * g)
  rw [← hc, Lift.Transports.left_eval, one_smul]
  have he : ε.rep⁻¹ * ((ε.residual w).rep⁻¹ * g) = w.rep⁻¹ * g := by
    simp only [residual, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [he]

end Conjugator

/-- Reindex a whole same-Levi family along an equality of inducing actions. -/
def SameLeviFamily.reindex {M : Subgroup G} {π τ : Representation ℂ M V}
    (R : SameLeviFamily M π) (h : π = τ) : SameLeviFamily M τ := h ▸ R

namespace RationalWeyl.FiberValue

variable {w : Lift D E} {π τ : Representation ℂ D.M V} {U : Subgroup G} {ρ : U →* ℂˣ}

/-- The operator component of a reindexed triple uses the reindexed family. -/
theorem reindex_normalized (Z : FiberValue w ρ π) (h : π = τ)
    (R : SameLeviFamily D.M π) (κ : ℂ) (hr : Z.R = w.normalizedOperator π R κ) :
    (Z.reindex h).R = w.normalizedOperator τ (R.reindex h) κ := by
  subst τ
  exact hr

/-- The exceptional equation for an independently given same-Levi family
on the original model, with left translation on the source functional. -/
theorem exceptional_normalized (ε : Conjugator D E) (u₀ : Lift D D) (π : Representation ℂ D.M V)
    (Z : FiberValue (ε.residual u₀) ρ (ε.toLift.act π))
    (R : SameLeviFamily D.M π) (R' : SameLeviFamily E.M (ε.toLift.act π)) (κ : ℂ)
    (h : ε.Square u₀ π R R')
    (hr : Z.R = (ε.residual u₀).normalizedOperator (ε.toLift.act π) R' κ) (he : Z.Equation) :
    u₀.ExceptionalEquation ε π (u₀.normalizedOperator π R κ) Z.source
      (ε.target u₀ π Z.target) := by
  rw [← ε.translate_normalizedOperator u₀ π R R' h κ, ← hr]
  exact exceptional ε u₀ π Z he

end RationalWeyl.FiberValue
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

namespace PositiveStep.Specialization

variable [MeasurableSpace F] [BorelSpace F] {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure F}
    {X : PositiveStep C p Y A v σ r} {ratio : ℂ → ℂ} (N : X.Specialization T μ₀ ratio)


/-- The same-Levi family at zero on the original inducing representation. -/
def untwisted (hY : Y.point 0 = 1) : SameLeviFamily (datum χ).M A.representation :=
  (N.R 0).reindex (lineSource_zero hY)

theorem original_normalized (hY : Y.point 0 = 1) :
    (N.original hY).R = w.normalizedOperator A.representation (N.untwisted hY) (N.κ 0) :=
  N.atZero.reindex_normalized (lineSource_zero hY) (N.R 0) (N.κ 0) rfl

end PositiveStep.Specialization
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

/-- Return the residual comparison to the given normalized self-lift, using
one conjugation square for the same-Levi operators at zero. -/
theorem exceptional_normalized (ε : Conjugator (datum ξ) (datum χ)) (u₀ : Lift (datum ξ) (datum ξ))
    (π : Representation ℂ (datum ξ).M A) (hπ : A.representation = ε.toLift.act π)
    {p₁ : LiftProduct a b (ε.residual u₀)} {X : PositiveStep C p₁ Y A v σ r}
    {B' : ArthurLine (InversionField F E)}
    (N : X.Specialization T x.μ.val (fun z => (B'.scalar x.lam z)⁻¹)) (hY : Y.point 0 = 1)
    (hB : B.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) (hq : q ∈ N.D)
    (hg : x.MatchesGrades d l g q)
    (chain : (X.family T x.μ.val).ChainAlong
      (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z)
      σ N.Ω N.Ωw q TorusLine.naturals)
    (hb : B'.roots.Perm B.roots)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B'.L z 0 = B.L z 0)
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B'.L z 1 = B.L z 1)
    (h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B'.epsilon z 0 = B.epsilon z 0)
    (R : SameLeviFamily (datum ξ).M π)
    (hs : ε.Square u₀ π R ((N.untwisted hY).reindex hπ)) :
    let Z := (N.original hY).reindex hπ
    u₀.ExceptionalEquation ε π (u₀.normalizedOperator π R (N.κ 0)) Z.source
      (ε.target u₀ π Z.target) := by
  have he := N.original_equation hY hB h hl he hq hg chain hb h₀ h₁ h₂
  have hr := (N.original hY).reindex_normalized hπ (N.untwisted hY) (N.κ 0)
    (N.original_normalized hY)
  exact FiberValue.exceptional_normalized ε u₀ π ((N.original hY).reindex hπ) R _ (N.κ 0)
    hs hr ((N.original hY).reindex_equation hπ he)

end CompactModel.PositiveStep.Specialization
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
