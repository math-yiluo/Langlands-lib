import Langlands.Endoscopy.GenericIntertwining.ConeTransport
import Langlands.Representation.Plancherel.ActualConjugateLeviTwist
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTransport
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # The inducing family of a transported unramified line -/

open scoped ValuativeRel
set_option maxHeartbeats 160000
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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open CommonLeviSplitting

variable {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ))
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (a : Lift (datum χ) (datum ψ))
    (ha : Dynamic.centralizer (moved χ a.rep) = Dynamic.centralizer ψ)

namespace CompactModel

private theorem pullback_admissible {H J : Type u} [Group H] [Group J]
    [TopologicalSpace H] [TopologicalSpace J] (B : SmoothRep.{0,u,uV} ℂ H)
    (e : J ≃ₜ* H) (hB : B.IsAdmissible) : (SmoothRep.pullback e B).IsAdmissible :=
  Langlands.isAdmissible_comp_continuousMulEquiv B.representation e hB

private theorem levi_val {H : Type u} [Group H] [TopologicalSpace H]
    [NonarchimedeanGroup H] [LocallyCompactSpace H] {D E : Parabolic H} (b : Lift D E) (m : D.M) :
    (b.levi m : H) = b.rep * (m : H) * b.rep⁻¹ := rfl

/-- The continuous equivalence of the two literal rational-point Levis. -/
def literalLevi : levi χ ≃ₜ* levi ψ := a.levi

/-- The inducing representation on the literal middle Levi, on the original carrier. -/
abbrev middleRep : SmoothRep.{0, u, uV} ℂ (levi ψ) := SmoothRep.pullback (literalLevi a).symm A

theorem middleRep_admissible (hadm : A.IsAdmissible) : (middleRep A a).IsAdmissible :=
  pullback_admissible A (literalLevi a).symm hadm

theorem middleRep_finite (hfin : A.HasFiniteLength) : (middleRep A a).HasFiniteLength :=
  SmoothRep.pullbackFunctor_preservesFiniteLength (literalLevi a).symm A hfin

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
private theorem homeomorph_coe (x : rationalPoints (parameterScheme χ)) :
    (parameterHomeomorph χ x : RationalPoint F G.X) =
      rationalPoints.map (Dynamic.Affine.centralizerHom χ) x := rfl

private theorem literalLevi_val (m : levi χ) :
    ((literalLevi a) m : RationalPoint F G.X) = a.rep * (m : RationalPoint F G.X) * a.rep⁻¹ :=
  levi_val a m

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem map_square {B C : GroupScheme (Spec (CommRingCat.of F))}
    (b : B ⟶ G) (c : C ⟶ G) (e : B ≅ C) (g : rationalPoints G)
    (he : e.hom ≫ c = b ≫ (G.innerIso g).hom) (x : rationalPoints B) :
    rationalPoints.map c (rationalPoints.map e.hom x) = g * rationalPoints.map b x * g⁻¹ := by
  rw [← RationalPointFamily.rationalPoints_map_comp_apply, he,
    RationalPointFamily.rationalPoints_map_comp_apply, rationalPoints_map_innerIso]
  rfl

/-- Conjugation on the actual Levi agrees with the map of centralizer schemes. -/
theorem leviIso_point (x : rationalPoints (parameterScheme χ)) :
    parameterHomeomorph ψ (rationalPoints.map (SourceCone.leviIso (G.innerIso a.rep) ha).hom x) =
      (literalLevi a) (parameterHomeomorph χ x) := by
  apply Subtype.ext
  exact (homeomorph_coe (χ := ψ)
    (rationalPoints.map (SourceCone.leviIso (G.innerIso a.rep) ha).hom x)).trans
    ((map_square _ _ _ _ (SourceCone.leviIso_comp (G.innerIso a.rep) ha) x).trans
    ((congrArg (fun y => a.rep * y * a.rep⁻¹) (homeomorph_coe x)).symm.trans
      (literalLevi_val a _).symm))

private theorem symm_square {B C H J : Type u}
    (b : B → H) (bi : H → B) (c : C → J) (ci : J → C) (d : H → J) (di : J → H)
    (f : B → C) (g : C → B) (hb : ∀ x, bi (b x) = x) (hc : ∀ y, c (ci y) = y)
    (hd : ∀ x, di (d x) = x) (hfg : ∀ x, f (g x) = x)
    (hf : ∀ x, c (f x) = d (b x)) (m : J) : g (ci m) = bi (di m) := by
  have h := hf (g (ci m))
  rw [hfg, hc] at h
  exact ((congrArg (fun y => bi (di y)) h).trans
    (by rw [hd, hb])).symm

omit [LocallyOfFiniteType G.X.hom] in
private theorem parameter_apply (x : unramifiedCharacters (normCharacters χ)) (m : levi χ) :
    (parameterTransport χ x).val m = x.val ((parameterHomeomorph χ).symm m) := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem inv_map {B C : GroupScheme (Spec (CommRingCat.of F))} (e : B ≅ C)
    (y : rationalPoints C) : rationalPoints.map e.hom (rationalPoints.map e.inv y) = y := by
  rw [← RationalPointFamily.rationalPoints_map_comp_apply, e.inv_hom_id]
  rfl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
private theorem inverse_square (e : parameterScheme χ ≅ parameterScheme ψ)
    (d : levi χ ≃ₜ* levi ψ)
    (hf : ∀ x, parameterHomeomorph ψ (rationalPoints.map e.hom x) = d (parameterHomeomorph χ x))
    (m : levi ψ) : rationalPoints.map e.inv ((parameterHomeomorph ψ).symm m) =
      (parameterHomeomorph χ).symm (d.symm m) :=
  symm_square (B := rationalPoints (parameterScheme χ)) (C := rationalPoints (parameterScheme ψ))
    (parameterHomeomorph χ) (parameterHomeomorph χ).symm
    (parameterHomeomorph ψ) (parameterHomeomorph ψ).symm d d.symm
    (rationalPoints.map e.hom) (rationalPoints.map e.inv)
    (parameterHomeomorph χ).symm_apply_apply (parameterHomeomorph ψ).apply_symm_apply
    d.symm_apply_apply (inv_map e) hf m

private theorem transport_literal (e : parameterScheme χ ≅ parameterScheme ψ) (z : ℂ)
    (m : levi ψ) : (parameterTransport ψ ((Y.transport e).point z)).val m =
      (Y.point z).val (rationalPoints.map e.inv ((parameterHomeomorph ψ).symm m)) :=
  (parameter_apply ((Y.transport e).point z) m).trans
    (Y.transport_apply e z ((parameterHomeomorph ψ).symm m))

omit [LocallyOfFiniteType G.X.hom] in
private theorem parameter_congr (x : unramifiedCharacters (normCharacters χ))
    {y : rationalPoints (parameterScheme χ)} {m : levi χ}
    (hy : y = (parameterHomeomorph χ).symm m) : x.val y = (parameterTransport χ x).val m :=
  (congrArg x.val hy).trans (parameter_apply x m).symm

private theorem parameter_square (e : parameterScheme χ ≅ parameterScheme ψ)
    (d : levi χ ≃ₜ* levi ψ)
    (hf : ∀ x, parameterHomeomorph ψ (rationalPoints.map e.hom x) = d (parameterHomeomorph χ x))
    (z : ℂ) (m : levi ψ) :
    (parameterTransport ψ ((Y.transport e).point z)).val m =
      (parameterTransport χ (Y.point z)).val (d.symm m) := by
  exact (transport_literal Y e z m).trans
    (parameter_congr (Y.point z) (inverse_square e d hf m))

theorem atLift_parameter (z : ℂ) (m : levi ψ) :
    (parameterTransport ψ ((Y.atLift a ha).point z)).val m =
      (parameterTransport χ (Y.point z)).val ((literalLevi a).symm m) :=
  parameter_square Y (SourceCone.leviIso (G.innerIso a.rep) ha) (literalLevi a)
    (leviIso_point a ha) z m

private def twistComp {H J : Type u} [Group H] [Group J] [TopologicalSpace H] [TopologicalSpace J]
    (d : J ≃ₜ* H) (B : SmoothRep.{0,u,uV} ℂ H) (α : H →* ℂˣ) (β : J →* ℂˣ)
    (hα : IsOpen (α.ker : Set H)) (hβ : IsOpen (β.ker : Set J)) (h : ∀ m, β m = α (d m)) :
    Representation.Equiv ((B.twist α hα).representation.comp d.toMonoidHom)
      ((SmoothRep.pullback d B).twist β hβ).representation :=
  ActualConjugateLeviTwist.pullbackTwistEquiv d B α β hα hβ h

/-- The original varying representation before any Weyl translation. -/
abbrev lineSource (z : ℂ) : Representation ℂ (datum χ).M A := (lineTwist Y A z).representation

/-- The equivalence for every value of the complex parameter has identity linear part. -/
def atLiftEquiv (z : ℂ) :
    (a.act (lineSource Y A z)).Equiv (lineTwist (Y.atLift a ha) (middleRep A a) z).representation :=
  twistComp (literalLevi a).symm A
    (parameterTransport χ (Y.point z)).val.toMonoidHom
    (parameterTransport ψ ((Y.atLift a ha).point z)).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker _ _) (unramifiedCharacter_isOpen_ker _ _)
    (atLift_parameter Y a ha z)

theorem atLiftEquiv_constant (z : ℂ) :
    (atLiftEquiv Y A a ha z).toLinearEquiv = (atLiftEquiv Y A a ha 0).toLinearEquiv := rfl

end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
