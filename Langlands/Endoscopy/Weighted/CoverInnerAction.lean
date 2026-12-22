import Langlands.Endoscopy.Weighted.CoverLieMotion
import Langlands.GroupScheme.Adjoint.RelativeQuotient
import Langlands.GroupScheme.AutomorphicActionBasePointHom
import Langlands.GroupScheme.IntegralModel.InducedGenericIso
import Langlands.GroupScheme.IntegralModel.SmoothIntersection
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Simultaneous conjugation through a common integral adjoint quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme AutomorphicAction LeviDescentActual
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

namespace CoverLieMotion

section Relative
variable {S : Scheme.{u}} {H G A : GroupScheme S}
  {p : G ⟶ A} (i : H ⟶ G) (hp : IsRelativeAdjointQuotient p)
  (hq : IsRelativeAdjointQuotient (i ≫ p))

/-- Compatibility can be tested after a flat surjective local lift to the
    source, even if a section has no lift over the base. -/
theorem action_comp (z : Over.mk (𝟙 S) ⟶ A.X) :
    (hq.innerAction.basePointIso z).hom ≫ i = i ≫ (hp.innerAction.basePointIso z).hom := by
  have := hq.isQuotient.1
  have := hq.isQuotient.2.1
  apply hom_ext_points
  intro T x
  change (x ≫ (hq.innerAction.basePointIso z).hom.hom.hom) ≫ i.hom.hom =
    (x ≫ i.hom.hom) ≫ (hp.innerAction.basePointIso z).hom.hom.hom
  rw [comp_basePointIso_hom, comp_basePointIso_hom]
  apply hom_ext_of_flat_surjective_local_lift (i ≫ p) (A.constantPoint z T)
  intro V b y hy
  rw [← Category.assoc, naturality, naturality, hy,
    act_center_quotient_lift hq.innerAction_restrict, MonObj.mul_comp, MonObj.mul_comp,
    GrpObj.inv_comp, Grp.comp_hom_hom, ← Category.assoc, Category.assoc b x,
    act_center_quotient_lift hp.innerAction_restrict]

theorem quotient_comp (z : Over.mk (𝟙 S) ⟶ A.X) :
    (hp.innerAction.basePointIso z).hom ≫ p = p ≫ (A.innerIso z).hom := by
  have := hp.isQuotient.1
  have := hp.isQuotient.2.1
  apply hom_ext_points
  intro T x
  change (x ≫ (hp.innerAction.basePointIso z).hom.hom.hom) ≫ p.hom.hom =
    (x ≫ p.hom.hom) ≫ (A.innerIso z).hom.hom.hom
  rw [comp_basePointIso_hom, comp_innerIso_hom]
  apply hom_ext_of_flat_surjective_local_lift p (A.constantPoint z T)
  intro V b y hy
  rw [← Category.assoc, naturality, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    hy, act_center_quotient_lift hp.innerAction_restrict, MonObj.mul_comp, MonObj.mul_comp,
    GrpObj.inv_comp, Category.assoc]

end Relative

section Generic
variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  {H G : GroupScheme (Spec (CommRingCat.of F))}
  {N : IntegralModel R F H} {M : IntegralModel R F G} {i : H ⟶ G}

theorem generic_square (M : IntegralModel R F G) (e : M.group ≅ M.group) :
    (GroupScheme.baseChange (Spec.algebraMap R F)).map e.hom ≫ M.genericIso.hom =
      M.genericIso.hom ≫ (M.inducedGenericIso M e).hom :=
  (IntegralModel.Iso.ofGroupIso M M e).generic_comm

theorem generic_comp (j : N.Hom M i) (e : N.group ≅ N.group) (f : M.group ≅ M.group)
    (h : e.hom ≫ j.hom = j.hom ≫ f.hom) :
    (N.inducedGenericIso N e).hom ≫ i = i ≫ (M.inducedGenericIso M f).hom := by
  apply (cancel_epi N.genericIso.hom).mp
  rw [← Category.assoc, ← generic_square N e,
    Category.assoc, ← j.generic_comm, ← Category.assoc, ← Functor.map_comp, h,
    Functor.map_comp, Category.assoc, generic_square M f,
    ← Category.assoc, j.generic_comm, Category.assoc]

theorem generic_inner (M : IntegralModel R F G) (z : M.integralSections) :
    (M.inducedGenericIso M (M.group.innerIso z)).hom = (G.innerIso (M.integralPointMap z)).hom := by
  apply (cancel_epi M.genericIso.hom).mp
  rw [← generic_square M (M.group.innerIso z),
    baseChange_innerIso_hom, innerIso_hom_comp]
  rfl

end Generic

attribute [local instance] actualDescentPointTop descentPointGroup

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H A : GroupScheme (Spec (CommRingCat.of F))}
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  {P : LocalFieldIntegralModel F A}

/-- The two integral groups have the same adjoint quotient, by the
    specified maps on both the integral and generic fibres. -/
structure CommonAdjoint (j : N.Hom M i) (P : LocalFieldIntegralModel F A) where
  p : G ⟶ A
  q : M.Hom P p
  original : IsRelativeAdjointQuotient q.hom
  cover : IsRelativeAdjointQuotient (j.hom ≫ q.hom)

namespace CommonAdjoint

variable {j : N.Hom M i} (D : CommonAdjoint j P) (z : P.integralSections)

def originalIso : G ≅ G := M.inducedGenericIso M (D.original.innerAction.basePointIso z)

def coverIso : H ≅ H := N.inducedGenericIso N (D.cover.innerAction.basePointIso z)

theorem commutes : (D.coverIso z).hom ≫ i = i ≫ (D.originalIso z).hom :=
  generic_comp j _ _ (action_comp j.hom D.original D.cover z)

theorem adjoint : (D.coverIso z).hom ≫ i ≫ D.p =
    (i ≫ D.p) ≫ (A.innerIso (P.integralPointMap z)).hom := by
  rw [← generic_inner]
  exact generic_comp (j.comp D.q) _ _ (quotient_comp D.cover z)

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

def points (e : G ≅ G) : rationalPoints G ≃ₜ* rationalPoints G where
  toMulEquiv := rationalPoints.mapEquiv e
  continuous_toFun := continuous_rationalPointMap F e.hom.hom.hom
  continuous_invFun := continuous_rationalPointMap F e.inv.hom.hom

def tangent (e : G ≅ G) : Space G ≃ₗ⁅F⁆ Space G where
  toFun := Lie.targetMapLieHom e.hom F
  invFun := Lie.targetMapLieHom e.inv F
  left_inv := Lie.targetMapLinear_hom_inv e F
  right_inv := Lie.targetMapLinear_inv_hom e F
  map_add' := map_add _
  map_smul' := map_smul _
  map_lie' {x y} := LieHom.map_lie (Lie.targetMapLieHom e.hom F) x y

/-- The actions on points and Lie algebras are induced by the two
    integral automorphisms evaluated at the very same section. -/
def motion : CoverLieMotion i M N where
  α := points (D.originalIso z)
  β := points (D.coverIso z)
  ψ := tangent (D.originalIso z)
  φ := tangent (D.coverIso z)
  group h := by
    have he := congrArg (fun f : H ⟶ G => rationalPoints.map f h) (D.commutes z).symm
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom] at he
    change (h ≫ i.hom.hom) ≫ (D.originalIso z).hom.hom.hom =
      (h ≫ (D.coverIso z).hom.hom.hom) ≫ i.hom.hom
    rwa [Category.assoc, Category.assoc]
  lie X := by
    change Lie.targetMapLinear (D.originalIso z).hom F (Lie.targetMapLinear i F X) =
      Lie.targetMapLinear i F (Lie.targetMapLinear (D.coverIso z).hom F X)
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, ← D.commutes,
      Lie.targetMapLinear_comp, LinearMap.comp_apply]
  original g Y := (smul_targetMapLieHom (D.originalIso z).hom g Y).symm
  cover h X := (smul_targetMapLieHom (D.coverIso z).hom h X).symm
  level g := by
    have he : M.Iso M (D.originalIso z) := IntegralModel.Iso.ofGroupIso M M _
    constructor
    · intro hg
      exact (rationalPoints.mapEquiv (D.originalIso z)).symm_apply_apply g ▸
        he.symm.toHom.map_mem_integralPoints hg
    · exact he.toHom.map_mem_integralPoints
  lattice X := by
    have he : N.Iso N (D.coverIso z) := IntegralModel.Iso.ofGroupIso N N _
    constructor
    · intro hx
      rw [← Lie.targetMapLinear_hom_inv (D.coverIso z) F X]
      exact he.symm.toHom.map_lieLattice_le
        ⟨(GenericLie.equiv ↥𝒪[F] H).symm (Lie.targetMapLinear (D.coverIso z).hom F X), hx, rfl⟩
    · intro hx
      exact he.toHom.map_lieLattice_le ⟨(GenericLie.equiv ↥𝒪[F] H).symm X, hx, rfl⟩

theorem differential [IsAffineHom A.X.hom] (X : Space H) :
    Lie.targetMapLinear (i ≫ D.p) F ((D.motion z).φ X) =
      P.integralPointMap z • Lie.targetMapLinear (i ≫ D.p) F X := by
  change Lie.targetMapLinear (i ≫ D.p) F (Lie.targetMapLinear (D.coverIso z).hom F X) =
    GroupScheme.adjoint A F (AffineWeil.sectionsCoeffEquiv F A (P.integralPointMap z)) _
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, D.adjoint,
    Lie.targetMapLinear_comp, LinearMap.comp_apply, Lie.targetMapLinear_innerIso]
  congr 2
  apply Over.OverMorphism.ext
  rw [AffineWeil.sectionsCoeffEquiv_left, constantPoint, Over.comp_left]
  change Spec.map (𝟙 (CommRingCat.of F)) ≫ (P.integralPointMap z).left =
    (P.integralPointMap z).left
  simp

end CommonAdjoint

end CoverLieMotion
end Langlands.Endoscopy.Weighted.RationalLie
