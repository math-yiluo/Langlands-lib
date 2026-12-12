import Langlands.Geometry.FormalGroup.DieudonneCovectorPrimitives
import Langlands.GroupScheme.Cartier.FiniteDualSchemes

/-! # Primitive covectors of affine commutative group schemes -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.DieudonneCovectors

open GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local instance coordinateCharP (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] :
    CharP (hopfAlgebra G.toGrp) p :=
  bialgebraCharP p k _

/-- The Witt module of primitive covectors in the actual coordinate algebra. -/
abbrev ofGroupScheme (G : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] :
    Submodule (WittVector p k) (WittCovector.Full p (hopfAlgebra G.toGrp)) :=
  primitives p k (hopfAlgebra G.toGrp)

variable {G H J : CommGroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]

/-- Pull back a primitive covector along the actual group homomorphism. -/
def pullbackCovector (f : G ⟶ H) :
    ofGroupScheme p k H →ₗ[WittVector p k] ofGroupScheme p k G :=
  map p k (pullback (CommGroupScheme.groupHom f)).hom

@[simp]
theorem pullbackCovector_id :
    pullbackCovector p k (𝟙 G) = LinearMap.id := by
  change map p k (pullback (𝟙 G.toGrp)).hom = LinearMap.id
  rw [GroupScheme.Cartier.FiniteDual.coordinatePullback_id]
  exact map_id p k

theorem pullbackCovector_comp (f : G ⟶ H) (g : H ⟶ J) :
    pullbackCovector p k (f ≫ g) =
      (pullbackCovector p k f).comp (pullbackCovector p k g) := by
  change map p k (pullback (CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom g)).hom = _
  rw [GroupScheme.Cartier.FiniteDual.coordinatePullback_comp]
  exact map_comp p k _ _

theorem pullbackCovector_frobenius (f : G ⟶ H) (x : ofGroupScheme p k H) :
    pullbackCovector p k f (frobenius p k (hopfAlgebra H.toGrp) x) =
      frobenius p k (hopfAlgebra G.toGrp) (pullbackCovector p k f x) :=
  map_frobenius p k _ x

theorem pullbackCovector_verschiebung (f : G ⟶ H) (x : ofGroupScheme p k H) :
    pullbackCovector p k f (verschiebung p k (hopfAlgebra H.toGrp) x) =
      verschiebung p k (hopfAlgebra G.toGrp) (pullbackCovector p k f x) :=
  map_verschiebung p k _ x

private def coordinatePointEquiv :
    WithConv (hopfAlgebra H.toGrp →ₐ[k] hopfAlgebra G.toGrp) ≃*
      ((Spec (CommRingCat.of (hopfAlgebra G.toGrp))).asOver (Spec (CommRingCat.of k)) ⟶ H.X) :=
  (AlgebraicGeometry.Spec.mapMulEquiv (R := k)).trans
    ((yonedaGrp.mapIso (hopfSpecIso H.toGrp)).app
      (op ((Spec (CommRingCat.of (hopfAlgebra G.toGrp))).asOver
        (Spec (CommRingCat.of k))))).groupIsoToMulEquiv

private theorem coordinatePointEquiv_pullback (f : G ⟶ H) :
    coordinatePointEquiv (k := k) (toConv (pullback (CommGroupScheme.groupHom f)).hom.toAlgHom) =
      (hopfSpecIso G.toGrp).hom.hom.hom ≫ (CommGroupScheme.groupHom f).hom.hom := by
  change ((hopfSpec (CommRingCat.of k)).map (pullback (CommGroupScheme.groupHom f)).op).hom.hom ≫
    (hopfSpecIso H.toGrp).hom.hom.hom = _
  rw [pullback_map]
  change ((Grp.forget _).map
      ((hopfSpecIso G.toGrp).hom ≫ CommGroupScheme.groupHom f ≫ (hopfSpecIso H.toGrp).inv)) ≫
    (Grp.forget _).map (hopfSpecIso H.toGrp).hom = _
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map, Category.comp_id]
  rfl

/-- The sum of group homomorphisms pulls back coordinates by convolution. -/
theorem coordinatePullback_add (f g : G ⟶ H) :
    toConv (pullback (CommGroupScheme.groupHom (f + g))).hom.toAlgHom =
      toConv (pullback (CommGroupScheme.groupHom f)).hom.toAlgHom *
        toConv (pullback (CommGroupScheme.groupHom g)).hom.toAlgHom := by
  apply (coordinatePointEquiv (k := k)).injective
  rw [map_mul, coordinatePointEquiv_pullback, coordinatePointEquiv_pullback,
    coordinatePointEquiv_pullback]
  exact congrArg Additive.toMul
    ((GroupScheme.evalHom G.toGrp H.toGrp _ (hopfSpecIso G.toGrp).hom.hom.hom).map_add
      (Additive.ofMul (CommGroupScheme.groupHom f)) (Additive.ofMul (CommGroupScheme.groupHom g)))

theorem pullbackCovector_add (f g : G ⟶ H) :
    pullbackCovector p k (f + g) = pullbackCovector p k f + pullbackCovector p k g := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change WittCovector.Full.map (pullback (CommGroupScheme.groupHom (f + g))).hom.toAlgHom x.val =
    WittCovector.Full.map (pullback (CommGroupScheme.groupHom f)).hom.toAlgHom x.val +
      WittCovector.Full.map (pullback (CommGroupScheme.groupHom g)).hom.toAlgHom x.val
  rw [← ofConv_toConv (pullback (CommGroupScheme.groupHom (f + g))).hom.toAlgHom,
    coordinatePullback_add]
  exact map_conv_mul p k _ _ x

/-- Pullback is additive in the homomorphism of commutative group schemes. -/
def pullbackHom : (G ⟶ H) →+
    (ofGroupScheme p k H →ₗ[WittVector p k] ofGroupScheme p k G) :=
  AddMonoidHom.mk' (pullbackCovector p k) (pullbackCovector_add p k)

@[simp]
theorem pullbackHom_apply (f : G ⟶ H) :
    pullbackHom p k f = pullbackCovector p k f := rfl

theorem pullbackCovector_nsmul (f : G ⟶ H) (n : ℕ) :
    pullbackCovector p k (n • f) = n • pullbackCovector p k f :=
  map_nsmul (pullbackHom p k) n f

end Langlands.DieudonneCovectors
