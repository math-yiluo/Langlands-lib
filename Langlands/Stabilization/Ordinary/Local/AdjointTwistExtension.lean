import Langlands.Stabilization.Ordinary.Local.AdjointTwistComparison
import Langlands.Endoscopy.Rigid.Global.TwistCompletion
import Langlands.GroupScheme.LocalGroupIsoBaseChangeEquivalence

/-! # Extension of a marked adjoint twist along a field embedding -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.GroupScheme.GaloisPointComparison Langlands.Galois
open Langlands.Endoscopy.Rigid Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

section

variable {F L : Type u} [Field F] [Field L] [Algebra F L]
    (emb : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)

/-- Extend a geometric point along the chosen map of algebraic closures
and regard it as a geometric point of the group over the new base. -/
noncomputable def extendTwistPoint (G : GroupScheme (Spec (CommRingCat.of F))) :
    G.affinePoints (CommAlgCat.of F (AlgebraicClosure F)) →*
      (baseChanged F L G).affinePoints (CommAlgCat.of L (AlgebraicClosure L)) :=
  (coefficientBaseChangeEquiv F L (AlgebraicClosure L) G).symm.toMonoidHom.comp
    (G.affinePointMap (CommAlgCat.ofHom emb))

/-- Pull back the family on geometric test schemes and change the ground field. -/
noncomputable def extendTwistChart {G H : GroupScheme (Spec (CommRingCat.of F))}
    (e : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) G) :
    baseChanged L (AlgebraicClosure L) (baseChanged F L H) ≅
      baseChanged L (AlgebraicClosure L) (baseChanged F L G) :=
  let r := (ringTestRestrictScalarsIso F L (AlgebraicClosure L)).hom ≫
    (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom emb).op
  let c := LocalGroupIso.ofBaseChangeIso (G := G) (H := H)
    (U := pointTest F (AlgebraicClosure F)) e.symm
  ((c.refine r).baseChangeFamily (baseMap F L)).toBaseChangeIso.symm

end

/-- The new twisting cocycle has the prescribed point values. The extended
chart preserves both the geometric point formula and marked morphisms. -/
def AdjointTwistExtensionStatement : Prop :=
  ∀ (F L : Type u) [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
    (emb : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F)
      (A.affinePoints (CommAlgCat.of F (AlgebraicClosure F))))
    (H : GroupScheme (Spec (CommRingCat.of F)))
    (e : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) G),
    IsConnectedReductive H → IsLocallyConstant a.val →
    IsAdjointTwist F (AlgebraicClosure F) hq a H e →
    let B := GroupScheme.baseChange (baseMap F (AlgebraicClosure F))
    let V := GroupScheme.baseChange (baseMap F L)
    let C := GroupScheme.baseChange (baseMap L (AlgebraicClosure L))
    let l := extendTwistChart emb e
    (∃ (hq' : IsAdjointQuotient (V.map q))
      (b : TwistedConjugacy.Cocycle Gal(AlgebraicClosure L/L)
        ((V.obj A).affinePoints (CommAlgCat.of L (AlgebraicClosure L)))),
      IsLocallyConstant b.val ∧ IsAdjointTwist L (AlgebraicClosure L) hq' b (V.obj H) l ∧
      (∀ σ, b.val σ = extendTwistPoint emb A (a.val (decompositionHom L emb σ))) ∧
      (a.val = 1 → b.val = 1)) ∧
    (∀ h, twistChart L (AlgebraicClosure L) l (extendTwistPoint emb H h) =
      extendTwistPoint emb G (twistChart F (AlgebraicClosure F) e h)) ∧
    ∀ (T : GroupScheme (Spec (CommRingCat.of F))) (i : T ⟶ G) (j : T ⟶ H),
      B.map j ≫ e.hom = B.map i → C.map (V.map j) ≫ l.hom = C.map (V.map i)

end Langlands.Stabilization.Ordinary.Local
