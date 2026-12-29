import Langlands.Stabilization.Geometric.Descent.SplitEllipticity
import Langlands.Stabilization.Geometric.Descent.StableBoundedLift
import Langlands.Stabilization.Geometric.Descent.InducedUnits
import Langlands.Stabilization.Geometric.Descent.GeometricTorus
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.Geometry

/-! # Elliptic semisimple sections transferred through a rational maximal torus -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.JordanComponents
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}

section Field

variable [CharZero F] {C : Component F} {i : T.toGrp ⟶ C.G}

/-- Test ellipticity of a maximal torus by the images of its rational cocharacters. -/
def EllipticEmbedding (i : T.toGrp ⟶ C.G) : Prop :=
  IsMaximalTorus i ∧ ∀ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp, IsCentral (ν ≫ i)

theorem semisimple_torus_image (hT : IsTorus T.toGrp) (i : T.toGrp ⟶ C.G)
    (t : rationalPoints T.toGrp) : C.Semisimple (rationalPoints.map i t) := by
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom T.toGrp.X.hom
  intro n ρ
  let f : CommAlgCat.of F F ⟶ CommAlgCat.of F (AlgebraicClosure F) :=
    CommAlgCat.ofHom (Algebra.ofId _ _)
  have h := SemisimplePoints.isSemisimple_of_isMultiplicativeType T.toGrp
    hT.isMultiplicativeType (ρ.restrict i) ((algSpec _).map f.op ≫ rationalPointEquiv F T.toGrp.X t)
  rw [MatrixRepresentation.affineMatrix_naturality, ← rationalMatrix_eq_affineMatrix,
    rationalMatrix_restrict, ← rationalPoints.map_apply] at h
  exact h

private theorem through_neutral (hi : IsMaximalTorus i) (t : rationalPoints T.toGrp) :
    ∃ j : T.toGrp ⟶ identityComponent (fullCentralizer C.reductive (rationalPoints.map i t)).group,
      j ≫ neutralι C.reductive (rationalPoints.map i t) = i := by
  let := hi.1.connectedSpace
  let H := fullCentralizer C.reductive (rationalPoints.map i t)
  have h : SubgroupFunctor.range i ≤ C.G.pointCentralizer (rationalPoints.map i t) := by
    intro U b hb
    obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp hb
    rw [mem_pointCentralizer, rationalPoints.map_apply, ← Category.assoc,
      ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
  refine ⟨IdentityComponent.factor _ (H.represents.factorHom i h), ?_⟩
  rw [neutralι, ← Category.assoc, IdentityComponent.factor_identityComponentι]
  exact H.represents.factorHom_comp _ _

/-- A central cocharacter of the neutral centralizer of any torus point
commutes with the torus, hence factors through it by maximality. -/
theorem EllipticEmbedding.elliptic (hi : EllipticEmbedding (C := C) i) (t : rationalPoints T.toGrp) :
    IsElliptic C.reductive (rationalPoints.map i t) := by
  intro ν hν
  let k := neutralι C.reductive (rationalPoints.map i t)
  obtain ⟨j, hj⟩ := through_neutral hi.1 t
  have hle : SubgroupFunctor.range (ν ≫ k) ≤ SubgroupFunctor.range i := by
    rw [← maximalTorusCentralizer F C.G C.reductive T i hi.1]
    intro U b hb
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hb
    intro V a s
    have he : s ≫ i.hom.hom = (s ≫ j.hom.hom) ≫ k.hom.hom := by
      rw [Category.assoc, ← Grp.comp_hom_hom, show j ≫ k = i from hj]
    rw [he, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
    exact (commute_of_mem_center (hν V (a ≫ x)) (s ≫ j.hom.hom)).map
      ((yonedaGrp.map k).app (Opposite.op V)).hom
  have hr : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.1.2.1.mono_overHom, rfl⟩
  have h := hi.2 (hr.factorHom _ hle)
  rw [hr.factorHom_comp] at h
  exact h

end Field

variable [NumberField F] {C D : Component F} {S : Finset (Place F)}

/-- A common rational torus containing the source point. The compatibility
condition concerns only split cocharacters central in the source. -/
structure EllipticTorusImage (C D : Component F) (x : C.points) where
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  source : torus.toGrp ⟶ C.G
  target : torus.toGrp ⟶ D.G
  elliptic : EllipticEmbedding (C := C) source
  maximal : IsMaximalTorus target
  compatible : ∀ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ torus.toGrp,
    IsCentral (ν ≫ source) → IsCentral (ν ≫ target)
  t : rationalPoints torus.toGrp
  represents : rationalPoints.map source t = x

namespace EllipticTorusImage

variable {x : C.points} (E : EllipticTorusImage C D x)

def image : D.points := rationalPoints.map E.target E.t

theorem semisimple : D.Semisimple E.image := semisimple_torus_image E.maximal.1 _ _

theorem elliptic_image : IsElliptic D.reductive E.image :=
  EllipticEmbedding.elliptic (C := D) ⟨E.maximal, fun ν => E.compatible ν (E.elliptic.2 ν)⟩ E.t

theorem bounded_iff : BoundedOutside S E.image ↔ BoundedOutside S x := by
  let := C.reductive.isAffineHom
  let := D.reductive.isAffineHom
  let := E.maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  let := isAffine_of_isAffineHom D.G.X.hom
  let := isAffine_of_isAffineHom E.torus.toGrp.X.hom
  have h : BoundedOutside S E.image ↔ BoundedOutside S E.t :=
    ⟨BoundedOutside.of_closed_map E.target E.maximal.2.1, BoundedOutside.map_points E.target⟩
  rw [h]
  have hs : BoundedOutside S (rationalPoints.map E.source E.t) ↔ BoundedOutside S E.t :=
    ⟨BoundedOutside.of_closed_map E.source E.elliptic.1.2.1, BoundedOutside.map_points E.source⟩
  rwa [E.represents, iff_comm] at hs

theorem indicator (hb : BoundedOutside S x) : stableIndicator D.reductive S E.image = 1 :=
  ite_eq_left ⟨E.elliptic_image, E.bounded_iff.mpr hb⟩

end EllipticTorusImage
end Langlands.Stabilization.Geometric.Descent
