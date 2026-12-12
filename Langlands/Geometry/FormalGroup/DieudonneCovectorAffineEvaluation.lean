import Langlands.Geometry.FormalGroup.DieudonneCovectorGroupScheme
import Langlands.Geometry.FormalGroup.ScalarTorsionSchemeExactness
import Langlands.GroupScheme.Absolute.BorelFieldExtensionMaximality

/-! # Evaluation of primitive covectors on affine tests -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.DieudonneCovectors

open GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism

variable {k : Type u} [Field k]

local notation "A[" G "]" => hopfAlgebra (CommGroupScheme.toGrp G)

variable {G H : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]

/-- View convolution of coordinate-algebra homomorphisms as multiplication
of points on the actual affine test. -/
abbrev affinePointEquiv (G : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]
    (T : CommAlgCat (CommRingCat.of k)) :
    WithConv (A[G] →ₐ[k] T) ≃* (CommGroupScheme.affineTest T ⟶ G.X) :=
  GroupScheme.BorelFieldExtension.hopfPointEquiv G.toGrp T

private theorem affinePointEquiv_left {T : CommAlgCat (CommRingCat.of k)} (a : A[G] →ₐ[k] T) :
    (affinePointEquiv G T (toConv a)).left =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (hopfSpecIso G.toGrp).hom.hom.hom.left :=
  GroupScheme.BorelFieldExtension.hopfPointEquiv_left G.toGrp T (toConv a)

theorem affinePointEquiv_comp_coeff {T U : CommAlgCat (CommRingCat.of k)}
    (f : T ⟶ U) (a : A[G] →ₐ[k] T) :
    affinePointEquiv G U (toConv (f.hom.comp a)) =
      (algSpec (CommRingCat.of k)).map f.op ≫ affinePointEquiv G T (toConv a) := by
  apply Over.OverMorphism.ext
  change (affinePointEquiv G U (toConv (f.hom.comp a))).left =
    ((algSpec (CommRingCat.of k)).map f.op).left ≫ (affinePointEquiv G T (toConv a)).left
  rw [affinePointEquiv_left, affinePointEquiv_left]
  change Spec.map (CommRingCat.ofHom (f.hom.comp a).toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) ≫ _
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

private theorem hopfSpec_map_pullback_comp (f : G ⟶ H) :
    Spec.map (CommRingCat.ofHom (pullback f.toMul).hom.toAlgHom.toRingHom) ≫
        (hopfSpecIso H.toGrp).hom.hom.hom.left =
        (hopfSpecIso G.toGrp).hom.hom.hom.left ≫ f.toMul.hom.hom.left := by
  let F : GroupScheme (Spec (CommRingCat.of k)) ⥤ Scheme.{u} :=
    Grp.forget (Over (Spec (CommRingCat.of k))) ⋙ Over.forget _
  change F.map ((hopfSpec (CommRingCat.of k)).map (pullback f.toMul).op) ≫
    F.map (hopfSpecIso H.toGrp).hom =
    F.map (hopfSpecIso G.toGrp).hom ≫ F.map f.toMul
  rw [pullback_map]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map, Category.comp_id]

/-- Postcomposition by a group homomorphism is precomposition with its
Hopf algebra pullback in affine coordinates. -/
theorem affinePointEquiv_comp_hom {T : CommAlgCat (CommRingCat.of k)}
    (f : G ⟶ H) (a : A[G] →ₐ[k] T) :
    affinePointEquiv H T (toConv (a.comp (pullback f.toMul).hom.toAlgHom)) =
      affinePointEquiv G T (toConv a) ≫ f.toMul.hom.hom := by
  apply Over.OverMorphism.ext
  change (affinePointEquiv H T (toConv (a.comp (pullback f.toMul).hom.toAlgHom))).left =
    (affinePointEquiv G T (toConv a)).left ≫ f.toMul.hom.hom.left
  rw [affinePointEquiv_left, affinePointEquiv_left]
  change Spec.map (CommRingCat.ofHom (pullback f.toMul).hom.toAlgHom.toRingHom ≫
    CommRingCat.ofHom a.toRingHom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, hopfSpec_map_pullback_comp, Category.assoc]

variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

private theorem map_test_conv_mul {A B : Type u} [CommRing A] [Bialgebra k A] [CharP A p]
    [CommRing B] [Algebra k B] [CharP B p] (x : primitives p k A)
    (a b : WithConv (A →ₐ[k] B)) :
    WittCovector.Full.map (a * b).ofConv x.val =
      WittCovector.Full.map a.ofConv x.val + WittCovector.Full.map b.ofConv x.val := by
  have he : (a * b).ofConv =
      (Algebra.TensorProduct.lift a.ofConv b.ofConv (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom k A) := AlgHom.ext (AlgHom.convMul_apply a b)
  let _ : CharP (A ⊗[k] A) p := bialgebraCharP p k _
  rw [he, WittCovector.Full.map_comp, LinearMap.comp_apply,
    (mem_primitives_iff p k A).mp x.property, map_add]
  simp only [← LinearMap.comp_apply, ← WittCovector.Full.map_comp,
    Algebra.TensorProduct.lift_comp_includeLeft, Algebra.TensorProduct.lift_comp_includeRight']

/-- Evaluating a primitive covector on convolution-valued points is a
homomorphism into the additive group of full covectors. -/
def evaluate {A B : Type u} [CommRing A] [Bialgebra k A] [CharP A p]
    [CommRing B] [Algebra k B] [CharP B p] (x : primitives p k A) :
    WithConv (A →ₐ[k] B) →* Multiplicative (WittCovector.Full p B) where
  toFun a := Multiplicative.ofAdd (WittCovector.Full.map a.ofConv x.val)
  map_one' := by
    have h := map_test_conv_mul x 1 (1 : WithConv (A →ₐ[k] B))
    rw [one_mul] at h
    exact add_eq_left.mp h.symm
  map_mul' a b := map_test_conv_mul x a b

@[simp]
theorem evaluate_toAdd {A B : Type u} [CommRing A] [Bialgebra k A] [CharP A p]
    [CommRing B] [Algebra k B] [CharP B p] (x : primitives p k A) (a : WithConv (A →ₐ[k] B)) :
    (evaluate x a).toAdd = WittCovector.Full.map a.ofConv x.val := rfl

end Langlands.DieudonneCovectors
