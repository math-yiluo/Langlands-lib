import Langlands.Ngo.Local.EndoscopicTransfer
import Langlands.GroupScheme.Loop.PicardSequence

/-! # The local Picard sequence for split endoscopic transfer -/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The affine kernel of endoscopic transfer has dimension the order
of the resultant of the two root data on the given arc. -/
def EndoscopicPicardStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (I : Type v) (J : Type w) [Finite I] [Finite J]
    (X : Type u) (Y : Type z) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (G : RootDatum I X Y) (H : RootDatum J X Y) [G.IsReduced] [H.IsReduced] [Finite G.weylGroup]
    (h : IsRootSubdatum G H) (b : G.Base) (c : H.Base),
    GoodCharacteristic K b → GoodCharacteristic K c →
    ∀ (S : Finset X) (hs : IsComplementaryHalf G H S)
      (a : toralInvariants K H →ₐ[K] PowerSeries K),
    transferArc (Cameral.invariants_le K h) a (rootDiscriminant K G) ≠ 0 →
    ∀ (M : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K G))))
      (N : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K H))))
      [IsAffine M.toGrp.X.left] [IsAffine N.toGrp.X.left]
      [Smooth M.toGrp.X.hom] [Smooth N.toGrp.X.hom]
      (e : affinePointFunctor M.toGrp ≅ Cameral.rootFunctor K G)
      (f : affinePointFunctor N.toGrp ≅ Cameral.rootFunctor K H),
    let i := Cameral.invariants_le K h
    let A := arcGroup (transferArc i a) M
    let B := arcGroup a N
    ∃ (_ : IsAffine A.toGrp.X.left) (_ : IsAffine B.toGrp.X.left)
      (_ : Smooth A.toGrp.X.hom) (_ : Smooth B.toGrp.X.hom),
    haveI : IsAffineHom A.toGrp.X.hom := isAffineHom_of_isAffine _
    haveI : IsAffineHom B.toGrp.X.hom := isAffineHom_of_isAffine _
    HasPicardSequence (endoscopicTransfer h a e f) (resultantOrder h i a hs) ∧
    lieColength (endoscopicTransfer h a e f) = ↑(resultantOrder h i a hs)

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.EndoscopicPicardStatement
