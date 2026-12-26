import Langlands.Endoscopy.GenericIntertwining.ResidualRegular

/-! # The continued family on the original source from the residual integral -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

universe u v

section General

variable {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {P Q : Parabolic H} (ε : Conjugator P Q)

/-- Every section has a flat extension if this holds on the conjugate model. -/
theorem Conjugator.flat_extensions {K : Subgroup H} {π : ℂ → Representation ℂ P.M V}
    (hK : ε.rep ∈ K)
    (h : ∀ z (v : Q.sections (ε.toLift.act (π z))), ∃ g : ∀ t, Q.sections (ε.toLift.act (π t)),
      Flat Q K (fun t => ε.toLift.act (π t)) g ∧ g z = v)
    (z : ℂ) (v : P.sections (π z)) :
    ∃ f : ∀ t, P.sections (π t), Flat P K π f ∧ f z = v := by
  obtain ⟨g, hg, hz⟩ := h z (ε.left (π z) v)
  let f : ∀ t, P.sections (π t) := fun t => (ε.left (π t)).symm (g t)
  have he (t : ℂ) : ε.left (π t) (f t) = g t := (ε.left (π t)).apply_symm_apply _
  refine ⟨f, ?_, (ε.left (π z)).injective ((he z).trans hz)⟩
  intro t k hk
  have ht := hg t (ε.rep * k) (K.mul_mem hK hk)
  rw [← he t, ← he 0, Conjugator.left_eval, Conjugator.left_eval, inv_mul_cancel_left] at ht
  exact ht

/-- The action on the original Levi obtained by restricting along conjugation. -/
def Conjugator.pullSource (τ : ℂ → Representation ℂ Q.M V) : ℂ → Representation ℂ P.M V :=
  fun z => (τ z).comp ε.toLift.levi.toMonoidHom

omit [LocallyCompactSpace H] in
theorem Conjugator.pullSource_act (τ : ℂ → Representation ℂ Q.M V) (z : ℂ) :
    τ z = ε.toLift.act (ε.pullSource τ z) := RationalWeyl.action_pullback ε.toLift (τ z)

end General

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open MeasureTheory

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

open HarmonicAnalysis MeasureTheory.Measure

attribute [local instance] pointCountable pointMeasurable pointBorel
attribute [local instance] quotientFieldCountable

variable [MeasurableSpace k] [BorelSpace k] {V : Type v} [AddCommGroup V] [Module ℂ V]


variable (ε : Conjugator (datum χ) (datum ψ)) (w : Lift (datum χ) (datum ξ))


namespace CompactModel.IntegralFamily

variable {C : CompactModel i} {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure k}
    {π : ℂ → Representation ℂ (datum χ).M V} {τ : ℂ → Representation ℂ (datum ψ).M V}

/-- Construct the continued integral family on the original parabolic by
translating its residual presentation, leaving both regions unchanged. -/
def translateBack (Y : IntegralFamily T μ₀ (ε.residual w) (fun z => ε.toLift.act (π z)))
    (hε : moved χ ε.rep = ψ) (hK : ε.rep ∈ C.K) : IntegralFamily T μ₀ w π where
  source := by
    have he : moved ψ (ε.residual w).rep = moved χ w.rep := by
      change moved ψ (w.rep * ε.rep⁻¹) = _
      refine (congrArg (fun c => moved c (w.rep * ε.rep⁻¹)) hε.symm).trans ?_
      rw [← moved_mul, inv_mul_cancel_right]
    rw [← he]
    exact Y.source
  target := Y.target
  start := Y.start
  domain := Y.domain
  regular := Y.regular
  J z hz := ε.translate w (π z) (Y.J z hz)
  quotients := translated_quotients ε w Y hK
  lifts := ε.flat_extensions hK Y.lifts
  smooth z := ε.toLift.smooth_of_equiv (Representation.Equiv.refl _) (Y.smooth z)
  integral z hz := T.integrates_translate ε w hε _ _ Y.source μ₀ (π z) _ (Y.integral z hz)

/-- Version allowing the residual family to be given in a propositionally
identified inducing action. -/
def fromResidual (Y : IntegralFamily T μ₀ (ε.residual w) τ)
    (hε : moved χ ε.rep = ψ) (hK : ε.rep ∈ C.K) (hπ : ∀ z, τ z = ε.toLift.act (π z)) :
    IntegralFamily T μ₀ w π :=
  translateBack ε w (π := π) ((show τ = fun z => ε.toLift.act (π z) from funext hπ) ▸ Y) hε hK

@[simp] theorem fromResidual_start (Y : IntegralFamily T μ₀ (ε.residual w) τ)
    (hε : moved χ ε.rep = ψ) (hK : ε.rep ∈ C.K) (hπ : ∀ z, τ z = ε.toLift.act (π z)) :
    (fromResidual ε w Y hε hK hπ).start = Y.start := by
  have e : τ = fun z => ε.toLift.act (π z) := funext hπ
  subst τ
  rfl

@[simp] theorem fromResidual_domain (Y : IntegralFamily T μ₀ (ε.residual w) τ)
    (hε : moved χ ε.rep = ψ) (hK : ε.rep ∈ C.K) (hπ : ∀ z, τ z = ε.toLift.act (π z)) :
    (fromResidual ε w Y hε hK hπ).domain = Y.domain := by
  have e : τ = fun z => ε.toLift.act (π z) := funext hπ
  subst τ
  rfl

end CompactModel.IntegralFamily
end RationalWeyl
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

/-- At the trivial twist the pulled-back line has exactly the original action. -/
theorem pullSource_zero (ε : Conjugator (datum ξ) (datum χ)) (hY : Y.point 0 = 1) :
    ε.pullSource (lineSource Y A) 0 = A.representation.comp ε.toLift.levi.toMonoidHom :=
  congrArg (fun τ : Representation ℂ (datum χ).M A => τ.comp ε.toLift.levi.toMonoidHom)
    (lineSource_zero hY)

/-- Compute the original integral family from the residual one. The original
normalization only needs to scale this continued integral on regular parameters. -/
theorem exceptional_from_residual (ε : Conjugator (datum ξ) (datum χ)) (u₀ : Lift (datum ξ) (datum ξ))
    (π : ℂ → Representation ℂ (datum ξ).M A)
    (hπ : ∀ z, lineSource Y A z = ε.toLift.act (π z))
    (hε : moved ξ ε.rep = χ) (hK : ε.rep ∈ C.K)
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
    (R : ∀ z, SameLeviFamily (datum ξ).M (π z)) (κ : ℂ → ℂ)
    (hR : let W := IntegralFamily.fromResidual ε u₀ (X.family T x.μ.val) hε hK hπ
      u₀.RegularScaling C.K.toSubgroup π W.domain W.J (fun z => (B.scalar x.lam z)⁻¹) R κ) :
    let Z := (N.original hY).reindex ((lineSource_zero (A := A) hY).symm.trans (hπ 0))
    u₀.ExceptionalEquation ε (π 0) (u₀.normalizedOperator (π 0) (R 0) (κ 0)) Z.source
      (ε.target u₀ (π 0) Z.target) := by
  refine exceptional_of_integrals ε u₀ π hπ hε hK N hY hB h hl he hq hg chain hb h₀ h₁ h₂
    (IntegralFamily.fromResidual ε u₀ (X.family T x.μ.val) hε hK hπ) ?_ ?_ ?_ R κ hR
  · rw [IntegralFamily.fromResidual_start]
    exact chain.isOpen
  · simp only [IntegralFamily.fromResidual_start]
    exact chain.converges
  · simp only [IntegralFamily.fromResidual_domain]
    exact (X.regular 0).frequently

end CompactModel.PositiveStep.Specialization
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
