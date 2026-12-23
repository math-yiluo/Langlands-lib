import Langlands.Ngo.Hitchin.PicardDiscReductionOfFiniteType

/-! # The stack kernel on affine tests as the product of the local kernels -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin

section Affine
variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H)

/-- Ngô, §4.9.1, on affine tests: for chosen discs `d x` at the points `x` of `S` and
presentations `P x` of the local kernels, the classes of the stack kernel over
`Spec A` correspond to the `A`-points of `∏ₓ Q x`, naturally in `A`, with kernel
products going to products, and so that the `x`-component of the class of `F` is
the class of the local reduction of `F` at `d x`. -/
def HasPicardDiscAffineReduction : Prop :=
  ∀ (_ : IsAffineHom J.toGrp.X.hom) (_ : IsAffineHom H.toGrp.X.hom)
    (_ : Smooth J.toGrp.X.hom) (_ : Smooth H.toGrp.X.hom)
    (V : (family X (Over.mk t)).left.Opens), IsIso ((CommGroupScheme.baseChange V.ι).map j) →
    ∀ (S : Finset (Over.mk t ⟶ X)), (∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V) →
    ∀ (Q : S → GroupScheme (Spec (.of Ω))) (d : S → FormalDisc X t),
      (∀ x, (d x).point = x.val.left) →
      ∀ (_ : ∀ x, IsAffineHom ((CommGroupScheme.baseChange (d x).map).obj J).toGrp.X.hom)
        (_ : ∀ x, IsAffineHom ((CommGroupScheme.baseChange (d x).map).obj H).toGrp.X.hom)
        (_ : ∀ x, Smooth ((CommGroupScheme.baseChange (d x).map).obj J).toGrp.X.hom)
        (_ : ∀ x, Smooth ((CommGroupScheme.baseChange (d x).map).obj H).toGrp.X.hom)
        (P : ∀ x, KernelPresentation
          (picardLaw (k := .of Ω) ((CommGroupScheme.baseChange (d x).map).obj J).toGrp)
          (mapGroupOfTwists (k := .of Ω) twistedTorsorStatement
            (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (d x).map).map j))) (Q x)),
      ∃ β : ∀ A : CommAlgCat.{u} Ω,
          (picardKernel (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j).obj
              (op ((algSpec (CommRingCat.of Ω)).obj (op A))) ≃
            ((algSpec (CommRingCat.of Ω)).obj (op A) ⟶ (GroupScheme.pi Q).X),
        (∀ (A A' : CommAlgCat.{u} Ω)
            (g : (algSpec (CommRingCat.of Ω)).obj (op A') ⟶
              (algSpec (CommRingCat.of Ω)).obj (op A))
            (q : (picardKernel (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j).obj
              (op ((algSpec (CommRingCat.of Ω)).obj (op A)))),
          β A' ((picardKernel (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j).map
              g.op q) = g ≫ β A q) ∧
        (∀ (A : CommAlgCat.{u} Ω)
            (R S' Q' : picardKernelFiber (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j
              ((algSpec (CommRingCat.of Ω)).obj (op A))),
          IsKernelProduct (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j R S' Q' →
            β A (Quotient.mk _ Q') = β A (Quotient.mk _ R) * β A (Quotient.mk _ S')) ∧
        ∀ (A : CommAlgCat.{u} Ω)
          (F : picardKernelFiber (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j
            ((algSpec (CommRingCat.of Ω)).obj (op A))) (x : S),
          IsDiscReduction j F (d x) ((P x).incl A (β A (Quotient.mk _ F) ≫ (Pi.π Q x).hom.hom))

end Affine

/-- The product description on affine tests, in the setting of
`PicardDiscReductionOfFiniteTypeStatement`. -/
def PicardDiscAffineReductionStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (t : Spec (.of Ω) ⟶ Spec (.of k)) {J H : CommGroupScheme (family X (Over.mk t)).left}
    (j : J ⟶ H), HasPicardDiscAffineReduction j

end Langlands.Ngo.Hitchin
