import Langlands.Ngo.Hitchin.PicardKernel

/-! # Representing the stack kernel from its values on affine tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- Let `Y` be a scheme over `Spec Ω` and `j : J ⟶ K` a map of commutative group
schemes on `Y` with `J` affine. Suppose that the stack kernel of `j` is thin on
every test scheme, and that on the affine tests `Spec A` its classes are
identified with the points of an affine group scheme `G` locally of finite type
over `Ω`, naturally in the `Ω`-algebra `A` and so that kernel products go to
products. Then a representation of the stack kernel exists whose group is
isomorphic to `G`, and whose classifying point on each affine test is the given
identification. -/
def PicardKernelAffineExtensionStatement : Prop :=
  ∀ (Ω : Type u) [CommRing Ω] (Y : Over (Spec (.of Ω))) {J K : CommGroupScheme Y.left}
    (j : J ⟶ K), IsAffineHom J.toGrp.X.hom →
    ∀ (G : GroupScheme (Spec (.of Ω))), IsAffineHom G.X.hom → LocallyOfFiniteType G.X.hom →
    ∀ (β : ∀ A : CommAlgCat.{u} Ω,
        (picardKernel Y j).obj (op ((algSpec (CommRingCat.of Ω)).obj (op A))) ≃
          ((algSpec (CommRingCat.of Ω)).obj (op A) ⟶ G.X)),
      (∀ (A A' : CommAlgCat.{u} Ω)
          (g : (algSpec (CommRingCat.of Ω)).obj (op A') ⟶ (algSpec (CommRingCat.of Ω)).obj (op A))
          (q : (picardKernel Y j).obj (op ((algSpec (CommRingCat.of Ω)).obj (op A)))),
        β A' ((picardKernel Y j).map g.op q) = g ≫ β A q) →
      (∀ (T : Over (Spec (.of Ω))) (R S : picardKernelFiber Y j T), Subsingleton (R ⟶ S)) →
      (∀ (A : CommAlgCat.{u} Ω)
          (R S Q : picardKernelFiber Y j ((algSpec (CommRingCat.of Ω)).obj (op A))),
        IsKernelProduct Y j R S Q →
          β A (Quotient.mk _ Q) = β A (Quotient.mk _ R) * β A (Quotient.mk _ S)) →
      ∃ (E : PicardKernelRepresentation Y j) (e : E.group.toGrp ≅ G),
        ∀ (A : CommAlgCat.{u} Ω)
          (F : picardKernelFiber Y j ((algSpec (CommRingCat.of Ω)).obj (op A))),
          E.point F ≫ e.hom.hom.hom = β A (Quotient.mk _ F)

end Langlands.Ngo.Hitchin
