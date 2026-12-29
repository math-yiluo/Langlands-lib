import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.Stabilization.Elliptic.RegularTransferUnique

/-! # Transport of strongly regular representatives along isomorphisms -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A point centralizer represented by `i` is carried by an isomorphism `φ` to the
centralizer of the image point, represented by `i ≫ φ`. -/
theorem isRepresentedBy_pointCentralizer_comp_iso {S : Scheme} {G G' H : GroupScheme S}
    (φ : G ≅ G') (x : 𝟙_ (Over S) ⟶ G.X) {i : H ⟶ G}
    (h : (G.pointCentralizer x).IsRepresentedBy i) :
    (G'.pointCentralizer (x ≫ φ.hom.hom.hom)).IsRepresentedBy (i ≫ φ.hom) := by
  have hiso : IsIso φ.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso φ).hom)
  have hmono : Mono i.hom.hom := h.1
  refine ⟨?_, ?_⟩
  · change Mono (i.hom.hom ≫ φ.hom.hom.hom)
    exact mono_comp _ _
  · ext T c
    rw [SubgroupFunctor.mem_range, mem_pointCentralizer]
    constructor
    · rintro ⟨y, rfl⟩
      have hy : y ≫ i.hom.hom ∈ (G.pointCentralizer x).carrier T := by
        rw [← h.2]
        exact ⟨y, rfl⟩
      rw [mem_pointCentralizer] at hy
      have e := congrArg (· ≫ φ.hom.hom.hom) hy
      simp only [MonObj.mul_comp, Category.assoc] at e
      change (y ≫ i.hom.hom ≫ φ.hom.hom.hom) * (toUnit T ≫ x ≫ φ.hom.hom.hom) =
        (toUnit T ≫ x ≫ φ.hom.hom.hom) * (y ≫ i.hom.hom ≫ φ.hom.hom.hom)
      exact e
    · intro hc
      have hc' : c ≫ φ.inv.hom.hom ∈ (G.pointCentralizer x).carrier T := by
        rw [mem_pointCentralizer]
        have e := congrArg (· ≫ φ.inv.hom.hom) hc
        simp only [MonObj.mul_comp, Category.assoc] at e
        have hφ : φ.hom.hom.hom ≫ φ.inv.hom.hom = 𝟙 _ := by
          rw [← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom]
        rw [hφ, Category.comp_id] at e
        exact e
      rw [← h.2] at hc'
      obtain ⟨y, hy⟩ := hc'
      refine ⟨y, ?_⟩
      have hy' : y ≫ i.hom.hom = c ≫ φ.inv.hom.hom := hy
      change y ≫ i.hom.hom ≫ φ.hom.hom.hom = c
      rw [← Category.assoc, hy', Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id,
        Grp.id_hom_hom, Category.comp_id]

/-- The same derived subgroup and simply connected cover with another maximal torus. -/
def _root_.Langlands.GroupScheme.AlgebraicFundamentalGroup.Choice.withTorus {k : Type}
    [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} (c : Choice k G)
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (hi : IsMaximalTorus i) : Choice k G :=
  { c with torus := T, inclusion := i, isMaximal := hi }

/-- If the composite of the cover with the derived inclusion is an isomorphism, so is the
projection from the preimage torus to the maximal torus. -/
theorem isIso_scToTorus_of_isIso {k : Type} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (a : Choice k G)
    (h : IsIso (a.covering ≫ a.derivedInclusion)) : IsIso a.scToTorus := by
  let f := subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion
  have : IsIso f := by
    change IsIso (pullback.snd (a.covering ≫ a.derivedInclusion) a.inclusion)
    infer_instance
  exact ⟨Additive.ofMul (inv f), congrArg Additive.ofMul (IsIso.hom_inv_id f),
    congrArg Additive.ofMul (IsIso.inv_hom_id f)⟩

variable {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- A rational point pushed along a composite with an isomorphism. -/
theorem rationalPoints_map_comp_iso {T : GroupScheme (Spec (CommRingCat.of F))}
    (i : T ⟶ G) (φ : G ≅ H) (t : rationalPoints T) :
    rationalPoints.map (i ≫ φ.hom) t = rationalPoints.map i t ≫ φ.hom.hom.hom := by
  change t ≫ (i ≫ φ.hom).hom.hom = (t ≫ i.hom.hom) ≫ φ.hom.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

/-- Transport of a strongly regular representative along an isomorphism `φ : G ≅ H`, with
the cover data of a choice `c` for `H`; ellipticity of the new choice is supplied. -/
def StrongRepresentative.transport (r : StrongRepresentative F G) (φ : G ≅ H) (c : Choice F H)
    (he : IsEllipticTorus (c.withTorus r.a.torus (r.a.inclusion ≫ φ.hom)
      (r.a.isMaximal.comp_iso φ))) :
    StrongRepresentative F H where
  a := c.withTorus r.a.torus (r.a.inclusion ≫ φ.hom) (r.a.isMaximal.comp_iso φ)
  t := r.t
  elliptic := he
  centralizer := by
    have h := isRepresentedBy_pointCentralizer_comp_iso φ _ r.centralizer
    change (H.pointCentralizer (rationalPoints.map (r.a.inclusion ≫ φ.hom) r.t)).IsRepresentedBy
      (r.a.inclusion ≫ φ.hom)
    rw [rationalPoints_map_comp_iso]
    exact h

theorem StrongRepresentative.transport_element (r : StrongRepresentative F G) (φ : G ≅ H)
    (c : Choice F H) (he) :
    (r.transport φ c he).element = rationalPoints.map φ.hom r.element := by
  change r.t ≫ (r.a.inclusion ≫ φ.hom).hom.hom = (r.t ≫ r.a.inclusion.hom.hom) ≫ φ.hom.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

/-- Points over an algebra are functorial in homomorphisms of group schemes. -/
def affinePointsMap (A : CommAlgCat (CommRingCat.of F)) (φ : G ⟶ H) :
    G.affinePoints A →* H.affinePoints A where
  toFun y := y ≫ φ.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' _ _ := MonObj.mul_comp _ _ _

theorem extendSection_map (A : Type) [CommRing A] [Algebra F A] (φ : G ⟶ H)
    (x : SectionPoints F G) :
    extendSection F H A (rationalPoints.map φ x) =
      affinePointsMap (CommAlgCat.of F A) φ (extendSection F G A x) := by
  change toUnit _ ≫ x ≫ φ.hom.hom = (toUnit _ ≫ x) ≫ φ.hom.hom
  rw [Category.assoc]

theorem affinePointsMap_iso_symm (A : CommAlgCat (CommRingCat.of F)) (φ : G ≅ H)
    (y : H.affinePoints A) :
    affinePointsMap A φ.hom (affinePointsMap A φ.inv y) = y := by
  change (y ≫ φ.inv.hom.hom) ≫ φ.hom.hom.hom = y
  rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

/-- Geometric conjugacy classes are carried along a homomorphism. -/
def GeometricClass.map (φ : G ⟶ H) : GeometricClass F G → GeometricClass F H :=
  ConjClasses.map (affinePointsMap (CommAlgCat.of F (AlgebraicClosure F)) φ)

theorem StrongRepresentative.stable_transport (r : StrongRepresentative F G) (φ : G ≅ H)
    (c : Choice F H) (he) :
    (r.transport φ c he).stable = GeometricClass.map φ.hom r.stable := by
  change ConjClasses.mk _ = ConjClasses.mk _
  rw [StrongRepresentative.transport_element, extendSection_map]

theorem GeometricClass.map_iso_symm (φ : G ≅ H) (z : GeometricClass F H) :
    GeometricClass.map φ.hom (GeometricClass.map φ.inv z) = z := by
  obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective z
  change ConjClasses.mk _ = ConjClasses.mk _
  rw [affinePointsMap_iso_symm]

end Langlands.Stabilization.Elliptic
