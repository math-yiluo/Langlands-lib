import Langlands.GroupScheme.AffineNormalSubgroupQuotientProof
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.SubgroupFunctor.ClosedZariskiDescent
import Langlands.GroupScheme.SubgroupPreimageQuotient
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.Torus.WeylGroupSchemeQuotientPoints

/-! # The two groups of components in geometric descent -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent GroupScheme.GaloisPointComparison

variable {F : Type u} [Field F]

namespace Components

variable (H : GroupScheme (Spec (CommRingCat.of F))) [Smooth H.X.hom] [IsAffineHom H.X.hom]

/-- An affine model of the fppf quotient by the identity component. -/
structure Model where
  group : GroupScheme (Spec (CommRingCat.of F))
  proj : H ⟶ group
  finiteType : LocallyOfFiniteType group.X.hom
  affine : IsAffineHom group.X.hom
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (identityComponentι H)) proj

/-- Fix a model using normality and existence of affine quotients over fields. -/
def model : Model H := by
  apply Classical.choice
  obtain ⟨P, q, hf, ha, hq⟩ := affineNormalSubgroupQuotient F H _ (identityComponentι H)
    (isClosedSubgroup_identityComponentι H) (isNormal_range_identityComponentι H)
  exact ⟨⟨P, q, hf, ha, hq⟩⟩

variable {H} (m : Model H)

namespace Model

/-- The kernel on sections is exactly the subgroup of neutral sections. -/
theorem ker_proj : (rationalPoints.map m.proj).ker = rationalIdentitySubgroup H := by
  ext x
  change x ≫ m.proj.hom.hom = 1 ↔ x ∈ (SubgroupFunctor.range (identityComponentι H)).carrier _
  rw [← mem_range_kernelι_iff, m.quotient.2.2.2]

/-- Compare the quotient of the rational points to the points of the quotient. -/
def comparison : RationalComponentQuotient H →* rationalPoints m.group :=
  rationalComponentLift H (rationalPoints.map m.proj) m.ker_proj.ge

@[simp] theorem comparison_projection (x : rationalPoints H) :
    m.comparison (rationalComponentProjection H x) = rationalPoints.map m.proj x := rfl

theorem comparison_injective : Function.Injective m.comparison := by
  refine (injective_iff_map_eq_one _).mpr ?_
  intro c hc
  obtain ⟨x, rfl⟩ := rationalComponentProjection_surjective H c
  apply MonoidHom.mem_ker.mp
  rw [ker_rationalComponentProjection, ← m.ker_proj]
  exact hc

theorem range_comparison : m.comparison.range = (rationalPoints.map m.proj).range := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨y, rfl⟩ := rationalComponentProjection_surjective H c
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨rationalComponentProjection H y, rfl⟩

/-- Over an algebraically closed field each component has a representative. -/
theorem comparison_surjective [IsAlgClosed F] : Function.Surjective m.comparison := by
  let := m.finiteType
  intro x
  obtain ⟨y, rfl⟩ := rationalPoints.map_surjective_of_surjective m.proj m.quotient.2.1 x
  exact ⟨rationalComponentProjection H y, rfl⟩

/-- Base change of this model is a model for the base-changed group. -/
def extend (L : Type u) [Field L] [Algebra F L] : Model (baseChanged F L H) where
  group := baseChanged F L m.group
  proj := (GroupScheme.baseChange (baseMap F L)).map m.proj
  finiteType := by
    let := m.finiteType
    change LocallyOfFiniteType (Limits.pullback.snd m.group.X.hom (baseMap F L))
    infer_instance
  affine := by let := m.affine; infer_instance
  quotient := by
    have h := m.quotient.baseChange (baseMap F L)
    rw [← SubgroupFunctor.range_baseChangeHom] at h
    have he : (GroupScheme.baseChange (baseMap F L)).map (identityComponentι H) =
        (baseChangeIso H (algebraMap F L)).hom ≫ identityComponentι (baseChanged F L H) :=
      (baseChangeIso_hom_identityComponentι H (algebraMap F L)).symm
    rw [he, SubgroupFunctor.range_iso_comp] at h
    exact h

theorem finite_points : Finite (rationalPoints m.group) := by
  let L := AlgebraicClosure F
  let : Finite (rationalPoints (baseChanged F L m.group)) :=
    Finite.of_surjective (m.extend L).comparison (m.extend L).comparison_surjective
  let := m.affine
  have : IsAffine m.group.X.left := isAffine_of_isAffineHom m.group.X.hom
  apply Finite.of_injective (rationalExtend F L m.group)
  intro x y h
  apply (rationalCoeffEquiv F m.group).injective
  apply GaloisPoint.extend_injective F L m.group
  simpa only [baseChangeCoeffEquiv_rationalExtend] using
    congrArg (baseChangeCoeffEquiv F L m.group) h

end Model
end Components

variable {G Q : GroupScheme (Spec (CommRingCat.of F))}
  (hQ : IsConnectedReductive Q) (x : rationalPoints Q)

/-- Full centralizer of the section in the quotient group. -/
def fullCentralizer (hQ : IsConnectedReductive Q) (x : rationalPoints Q) :
    SubgroupFunctor.ClosedRepresentative (Q.pointCentralizer x) := by
  let := hQ.isAffineHom
  exact .ofIsClosedRepresentable (Q.pointCentralizer_isClosedRepresentable x)

local notation "C" => (fullCentralizer hQ x)

instance fullCentralizerAffine : IsAffineHom (C).group.X.hom := by
  let := hQ.isAffineHom
  exact (C).closed.isAffineHom

instance fullCentralizerFiniteType : LocallyOfFiniteType (C).group.X.hom := by
  let := hQ.smooth
  let : IsClosedImmersion (C).hom.hom.hom.left := (C).closed
  rw [← Over.w (C).hom.hom.hom]
  infer_instance

variable [CharZero F]

instance fullCentralizerSmooth : Smooth (C).group.X.hom :=
  affineCartierSmooth F _ inferInstance inferInstance

/-- Inclusion of the neutral centralizer in the quotient group. -/
def neutralι : identityComponent (C).group ⟶ Q := identityComponentι (C).group ≫ (C).hom

theorem neutralι_closed : IsClosedSubgroup (neutralι hQ x) :=
  (isClosedSubgroup_identityComponentι (C).group).comp (C).closed

/-- The group carrying the descended distributions is the inverse image in `G`. -/
abbrev descendant (q : G ⟶ Q) := SubgroupPreimage.groupScheme q (neutralι hQ x)

def descendantι (q : G ⟶ Q) : descendant hQ x q ⟶ G :=
  SubgroupPreimage.inclusion q (neutralι hQ x)

theorem descendantι_closed (q : G ⟶ Q) : IsClosedSubgroup (descendantι hQ x q) :=
  SubgroupPreimage.isClosedSubgroup q _ (neutralι_closed hQ x)

theorem range_descendantι (q : G ⟶ Q) :
    SubgroupFunctor.range (descendantι hQ x q) =
      (SubgroupFunctor.range (neutralι hQ x)).comap q :=
  SubgroupPreimage.range_inclusion q _

/-- The rational denominator uses a quotient of rational point groups. -/
abbrev RationalComponents := RationalComponentQuotient (C).group

/-- The stable denominator uses rational points of the scheme quotient. -/
abbrev StableComponents := rationalPoints (Components.model (C).group).group

instance finiteStableComponents : Finite (StableComponents hQ x) :=
  (Components.model (C).group).finite_points

/-- Forget a rational representative, retaining the component it represents. -/
def componentMap : RationalComponents hQ x →* StableComponents hQ x :=
  (Components.model (C).group).comparison

theorem componentMap_injective : Function.Injective (componentMap hQ x) :=
  (Components.model (C).group).comparison_injective

end Langlands.Stabilization.Geometric.Descent
