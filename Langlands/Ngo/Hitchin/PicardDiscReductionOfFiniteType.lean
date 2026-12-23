import Langlands.Ngo.Hitchin.PicardDiscReduction

/-! # Disc reductions with affine local kernels of finite type -/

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

section Reduction
variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)}
variable {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H)

/-- The product description of the stack kernel together with its identification
with the local kernels: for chosen discs `d x` at the points `x` of `S` and chosen
presentations `P x` of the local kernels by affine group schemes `Q x` locally of
finite type over `Ω`, there is a representation of the stack kernel by `∏ₓ Q x`
whose `x`-component, on every affine test `Spec A`, is the class of the local
reduction of the global object at `d x`. -/
def HasPicardDiscReductionOfFiniteType : Prop :=
  ∀ (_ : IsAffineHom J.toGrp.X.hom) (_ : IsAffineHom H.toGrp.X.hom)
    (_ : Smooth J.toGrp.X.hom) (_ : Smooth H.toGrp.X.hom)
    (V : (family X (Over.mk t)).left.Opens), IsIso ((CommGroupScheme.baseChange V.ι).map j) →
    ∀ (S : Finset (Over.mk t ⟶ X)), (∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V) →
    ∀ (Q : S → GroupScheme (Spec (.of Ω))) (d : S → FormalDisc X t),
      (∀ x, IsAffineHom (Q x).X.hom) → (∀ x, LocallyOfFiniteType (Q x).X.hom) →
      (∀ x, (d x).point = x.val.left) →
      ∀ (_ : ∀ x, IsAffineHom ((CommGroupScheme.baseChange (d x).map).obj J).toGrp.X.hom)
        (_ : ∀ x, IsAffineHom ((CommGroupScheme.baseChange (d x).map).obj H).toGrp.X.hom)
        (_ : ∀ x, Smooth ((CommGroupScheme.baseChange (d x).map).obj J).toGrp.X.hom)
        (_ : ∀ x, Smooth ((CommGroupScheme.baseChange (d x).map).obj H).toGrp.X.hom)
        (P : ∀ x, KernelPresentation
          (picardLaw (k := .of Ω) ((CommGroupScheme.baseChange (d x).map).obj J).toGrp)
          (mapGroupOfTwists (k := .of Ω) twistedTorsorStatement
            (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (d x).map).map j))) (Q x)),
      ∃ (R : PicardKernelRepresentation (Over.mk (projection X (Over.mk t))) j)
        (e : R.group.toGrp ≅ GroupScheme.pi Q),
        ∀ (A : CommAlgCat.{u} Ω) (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A))
          (x : S), IsDiscReduction j F (d x)
            ((P x).incl A (R.point F ≫ e.hom.hom.hom ≫ (Pi.π Q x).hom.hom))

end Reduction

/-- The product description with the identification of each factor with the local
reduction at the corresponding disc, in the setting of `PicardDiscProductStatement`. -/
def PicardDiscReductionOfFiniteTypeStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (t : Spec (.of Ω) ⟶ Spec (.of k)) {J H : CommGroupScheme (family X (Over.mk t)).left}
    (j : J ⟶ H), HasPicardDiscReductionOfFiniteType j

end Langlands.Ngo.Hitchin
