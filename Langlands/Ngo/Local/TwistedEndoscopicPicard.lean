import Langlands.Ngo.Local.GeometricResultant

/-! # The twisted endoscopic Picard sequence and resultant order -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
universe u v w z t

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Local
open Cameral

attribute [local instance] HasTransfer.affinePull HasTransfer.smoothPull

/-- For twisted root realizations the geometric dimension of the kernel is
the order of the resultant in every common frame. Restriction of scalars
gives the kernel over the ground field. -/
def TwistedEndoscopicPicardStatement : Prop :=
  ∀ (k K L : Type u) [Field k] [Field K] [Field L] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [IsAlgClosed L]
    (I : Type v) (J : Type w) [Finite I] [Finite J]
    (X : Type u) (Y : Type z) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (G : RootDatum I X Y) (H : RootDatum J X Y) [G.IsReduced] [H.IsReduced] [Finite G.weylGroup]
    (h : IsRootSubdatum G H) (bG : G.Base) (bH : H.Base),
    GoodCharacteristic k bG → GoodCharacteristic k bH →
    ∀ (S : Scheme.{u}) (f : S ⟶ Spec (CommRingCat.of k))
      (D E C : Type t) [Group D] [Group E] [Group C]
      (ρ : EtaleRightTorsor S D) (σ : EtaleRightTorsor S E) (Q : EtaleRightTorsor S C)
      (a : D →* G.Aut) (b : E →* H.Aut) (θ : C →* D) (φ : C →* E)
      (A : ToralTwist f ρ a) (B : ToralTwist f σ b)
      (δ : Q.ChangeOfGroup ρ θ) (η' : Q.ChangeOfGroup σ φ)
      (ν : B.base.bundle ⟶ A.base.bundle) (l : IsFramedTransfer h A B δ η' ν)
      (M : GroupScheme A.base.bundle.left) (N : GroupScheme B.base.bundle.left)
      [IsCommMonObj M.X] [IsCommMonObj N.X] [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]
      [Smooth M.X.hom] [Smooth N.X.hom] (e : Evaluation A M) (e' : Evaluation B N),
    e.IsRoot → e'.IsRoot → ∀ (w : HasTransfer l e e')
      (x : Spec (CommRingCat.of (PowerSeries K)) ⟶ B.base.bundle.left)
      (hx : (x ≫ B.base.bundle.hom) ≫ f = Spec.algebraMap k (PowerSeries K)),
    ((Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ x) ≫ ν.left) ⁻¹ᵁ A.regular = ⊤ →
    ∀ (T : Finset X) (hs : IsComplementaryHalf G H T),
    let r := discCoefficientExtensionMap K L ≫ x ≫ B.base.bundle.hom
    Nonempty (Q.F.obj (op (Over.mk r))) ∧ ∀ s : Q.F.obj (op (Over.mk r)),
      let c := extendParameter (Y := B.base.bundle) L x
      let t := discResultant s c (discCoefficientExtensionMap_over L hx) h η' hs
      t ≠ 0 ∧ HasResidueKernel k (w.atParameter x) t.order.toNat

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.TwistedEndoscopicPicardStatement
