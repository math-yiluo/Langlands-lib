import Langlands.Endoscopy.GenericIntertwining.PositiveEvaluation

/-! # Returning a positive line to its original inducing representation -/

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

section Values

variable {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type uW} [AddCommGroup V] [Module ℂ V]
    {P Q : Parabolic H} {U : Subgroup H} {ρ : U →* ℂˣ} {w : Lift P Q}

/-- A specialized operator and its two functionals, indexed by the inducing
representation so they can be transported together along an equality. -/
structure FiberValue (w : Lift P Q) (ρ : U →* ℂˣ) (π : Representation ℂ P.M V) where
  R : (P.ind π).IntertwiningMap (Q.ind (w.act π))
  source : Whittaker.functionals U ρ (P.ind π)
  target : Whittaker.functionals U ρ (Q.ind (w.act π))

namespace FiberValue

variable {π π' : Representation ℂ P.M V} (Z : FiberValue w ρ π)

def Equation : Prop := w.WhittakerEquation π Z.R Z.source Z.target

def reindex (h : π = π') : FiberValue w ρ π' := h ▸ Z

theorem reindex_equation (h : π = π') (he : Z.Equation) :
    (Z.reindex h).Equation := by
  subst π'
  exact he

/-- Left translation acts on the argument of the source functional. -/
theorem exceptional (ε : Conjugator P Q) (w : Lift P P) (π : Representation ℂ P.M V)
    (Z : FiberValue (ε.residual w) ρ (ε.toLift.act π))
    (he : (ε.residual w).WhittakerEquation (ε.toLift.act π) Z.R Z.source Z.target) :
    w.ExceptionalEquation ε π (ε.translate w π Z.R) Z.source (ε.target w π Z.target) := by
  apply LinearMap.ext
  intro f
  exact (ε.target_translate w π Z.target Z.R f).trans (LinearMap.congr_fun he (ε.left π f))

end FiberValue

omit [LocallyCompactSpace H] in
/-- Starting with a representation on the conjugate Levi, its pullback
to the original Levi supplies the action identity for translation. -/
theorem action_pullback (a : Lift P Q) (π : Representation ℂ Q.M V) :
    π = a.act (π.comp a.levi.toMonoidHom) := by
  apply MonoidHom.ext
  intro m
  change π m = π (a.levi (a.levi.symm m))
  rw [a.levi.apply_symm_apply]

end Values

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

private theorem twist_trivial {H : Type u} [Group H] [TopologicalSpace H]
    (B : SmoothRep.{0,u,uW} ℂ H) (α : H →* ℂˣ) (hα : IsOpen (α.ker : Set H))
    (h : ∀ m, α m = 1) : (B.twist α hα).representation = B.representation := by
  apply MonoidHom.ext
  intro m
  apply LinearMap.ext
  intro b
  change (α m : ℂ) • B.representation m b = B.representation m b
  rw [h, Units.val_one, one_smul]

/-- A line through the trivial character gives the original action at zero. -/
theorem lineSource_zero (hY : Y.point 0 = 1) : lineSource Y A 0 = A.representation := by
  exact twist_trivial A (parameterTransport χ (Y.point 0)).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker _ _) (fun m => by rw [hY, map_one]; rfl)

namespace PositiveStep.Specialization

variable [MeasurableSpace F] [BorelSpace F] {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure F}
    {X : PositiveStep C p Y A v σ r} {ratio : ℂ → ℂ} (N : X.Specialization T μ₀ ratio)

def atZero : FiberValue w N.ρ (lineSource Y A 0) := ⟨N.normalized 0, N.Ω 0, N.Ωw 0⟩

/-- Index all three values by the untwisted representation. -/
def original (hY : Y.point 0 = 1) : FiberValue w N.ρ A.representation :=
  N.atZero.reindex (lineSource_zero hY)

theorem original_of_whittaker (hY : Y.point 0 = 1)
    (h : w.WhittakerEquation (lineSource Y A 0) (N.normalized 0) (N.Ω 0) (N.Ωw 0)) :
    (N.original hY).Equation :=
  N.atZero.reindex_equation (lineSource_zero hY) h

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

/-- Compare scalar lines up to a permutation of the roots and equalities
of the local factors on a punctured neighborhood. -/
theorem original_equation {B' : ArthurLine (InversionField F E)}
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
    (h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B'.epsilon z 0 = B.epsilon z 0) :
    (N.original hY).Equation := by
  have hr : RegularValues C x d σ g N.evaluations q :=
    IntegralFamily.ChainAt.regularValues N.evaluations chain.toChainAt (X.unnormalized_eq T x.μ.val)
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum χ).sections (lineSource Y A z),
      N.normalized z f = (B.scalar x.lam z)⁻¹ • X.unnormalized T x.μ.val z f := by
    filter_upwards [ArthurLine.scalar_congr x.lam hb h₀ h₁ h₂, N.scaling_eventually] with z eq hz
    intro f
    exact (hz f).trans (congrArg (fun u : ℂ => u⁻¹ • X.unnormalized T x.μ.val z f) eq)
  exact N.original_of_whittaker hY (hr.whittaker hB h hl he N.evaluations hq hg hn)

/-- In the exceptional branch the positive line starts on the conjugated
model. The scalar for the original lift is compared with that of the residual
operator before translating back. -/
theorem exceptional (ε : Conjugator (datum ξ) (datum χ)) (u₀ : Lift (datum ξ) (datum ξ))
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
    (h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B'.epsilon z 0 = B.epsilon z 0) :
    let Z := (N.original hY).reindex hπ
    u₀.ExceptionalEquation ε π (ε.translate u₀ π Z.R) Z.source (ε.target u₀ π Z.target) :=
  FiberValue.exceptional ε u₀ π ((N.original hY).reindex hπ)
    ((N.original hY).reindex_equation hπ
      (N.original_equation hY hB h hl he hq hg chain hb h₀ h₁ h₂))

end CompactModel.PositiveStep.Specialization
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
