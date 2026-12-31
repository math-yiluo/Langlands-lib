import Langlands.Endoscopy.Rigid.Global.ReferenceCentralizer
import Langlands.Endoscopy.Rigid.Global.LocalReference
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.Stabilization.Geometric.Descent.StronglyRegularTorusLift

/-! # Rational sections and their centralizers over a completion -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open _root_.CategoryTheory.CartesianMonoidalCategory GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

section SectionPoint

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  (x : rationalPoints G)

theorem affineMap_sectionPoint {K L : Type u} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (f : K →ₐ[F] L) : Lie.affineMap G f (sectionPoint K x).val = (sectionPoint L x).val := by
  rw [sectionPoint_val, sectionPoint_val, Lie.affineMap_apply, ← Category.assoc, comp_toUnit]

variable [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)

local notation "K" => AlgebraicClosure F
local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)
local notation "b" => baseMap F (Completion v)
local notation "Gv" => baseChanged F (Completion v) G
local notation "Av" => CommAlgCat.of (Completion v) (Completion v)

/-- The rational point of the completed group induced by a section. -/
def sectionAtPlace : (Gv).affinePoints Av :=
  rationalCoeffEquiv L Gv (rationalExtend F L G x)

theorem sectionAtPlace_map (f : G ⟶ H) :
    sectionAtPlace (rationalPoints.map f x) v =
      (Gv).affinePointsTarget (atCompletion v f) Av (sectionAtPlace x v) := by
  unfold sectionAtPlace
  rw [← rationalCoeffEquiv_map, rationalExtend_eq_baseChangeSectionHom,
    rationalExtend_eq_baseChangeSectionHom, rationalPoints.map_apply, rationalPoints.map_apply,
    baseChangeSectionHom_naturality]

/-- Localization along the chosen embedding agrees with the section
obtained by base change, independently of the embedding. -/
theorem rationalAtPlace_sectionPoint :
    rationalAtPlace ιF v (sectionPoint K x) = sectionPoint M (rationalExtend F L G x) := by
  apply Subtype.ext
  apply (coefficientBaseChangeEquiv F L M G).injective
  change coefficientBaseChangeEquiv F L M G (localizePoint ιF v G (sectionPoint K x).val) =
    coefficientBaseChangeEquiv F L M G (GaloisPoint.extend L M Gv
      (rationalCoeffEquiv L Gv (rationalExtend F L G x)))
  rw [localizePoint_eq, affineMap_sectionPoint, coefficientBaseChangeEquiv_extend,
    coefficientBaseChangeEquiv_rationalCoeffEquiv, baseChangeCoeffEquiv_rationalExtend]
  exact (affineMap_sectionPoint x (IsScalarTower.toAlgHom F L M)).symm

theorem sectionAtPlace_extend :
    (rationalAtPlace ιF v (sectionPoint K x)).val =
      (Gv).affinePointMap (CommAlgCat.ofHom (Algebra.ofId L M)) (sectionAtPlace x v) := by
  rw [rationalAtPlace_sectionPoint]
  rfl

/-- A single bound on the geometric centralizer over the number field
identifies the centralizer over the algebraic closure at every place. -/
theorem sectionAtPlace_centralizer [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (hi : IsClosedSubgroup i)
    (h : Rigid.pointCentralizer (sectionPoint K x).val ≤ pointSubgroup K i) :
    Rigid.pointCentralizer (rationalAtPlace ιF v (sectionPoint K x)).val =
      pointSubgroup M (atCompletion v i) := by
  rw [rationalAtPlace_sectionPoint]
  have he := G.range_eq_pointCentralizer x (centralizer_le_of_sectionPoint K x i hi h)
  have hl := congrArg (fun P : SubgroupFunctor G => P.baseChange b) he
  rw [← SubgroupFunctor.range_baseChangeHom, GroupScheme.pointCentralizer_baseChange,
    ← Stabilization.Geometric.Descent.baseChangeSectionHom_eq_symm,
    ← rationalExtend_eq_baseChangeSectionHom] at hl
  exact sectionPoint_centralizer_eq M (rationalExtend F L G x)
    (T := (CommGroupScheme.baseChange b).obj T) (atCompletion v i) hl.ge

end SectionPoint

namespace TorusMatch

open GroupScheme.AlgebraicFundamentalGroup Stabilization.Elliptic Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {G J : GroupScheme (Spec (CommRingCat.of F))}
  {B : CoverDiagram G} {a : CompatibleChoices B.p} {H : Component F} {b : Choice F H.G}
  {e : b.lattice (AlgebraicClosure F) ≃ₗ[ℤ] a.source.lattice (AlgebraicClosure F)}
  {Z : EndoscopicCenter B a H b e} {s : Choice F G} (w : TorusMatch Z s)
  (t : rationalPoints b.torus.toGrp)

/-- Map the rational point of the endoscopic torus into the original group. -/
def originalSection : rationalPoints G :=
  rationalPoints.map s.inclusion (rationalPoints.map (CommGroupScheme.groupHom w.u.inv) t)

variable (x : rationalPoints J) (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)
  (h : Rigid.pointCentralizer (sectionPoint (AlgebraicClosure F) (w.originalSection t)).val ≤
    pointSubgroup (AlgebraicClosure F) s.inclusion)

local notation "K" => AlgebraicClosure F

/-- Construct the local reference data simultaneously from two rational
sections and the geometric centralizer bound over the number field. -/
def referenceAtPlace : LocalReference w ιF v (sectionPoint K (w.originalSection t))
    (sectionPoint K x) where
  torusPoint := sectionAtPlace t v
  innerPoint := sectionAtPlace x v
  original := by
    rw [sectionAtPlace_extend, originalSection, sectionAtPlace_map, sectionAtPlace_map]
    rfl
  inner := sectionAtPlace_extend x ιF v
  centralizer := by
    have := B.quotient.isConnectedReductive.isAffineHom
    have := B.quotient.isConnectedReductive.smooth
    exact sectionAtPlace_centralizer (w.originalSection t) ιF v s.inclusion s.isMaximal.2.1 h

theorem referenceAtPlace_original :
    (w.referenceAtPlace t x ιF v h).originalPoint = sectionAtPlace (w.originalSection t) v := by
  unfold originalSection
  rw [sectionAtPlace_map, sectionAtPlace_map]
  rfl

theorem referenceAtPlace_endoscopic :
    (w.referenceAtPlace t x ιF v h).endoscopicPoint =
      sectionAtPlace (rationalPoints.map b.inclusion t) v := by
  rw [sectionAtPlace_map]
  rfl

end TorusMatch

end Langlands.Endoscopy.Rigid.Global
