import Langlands.Ngo.Local.FixedWeilDescent
import Langlands.Ngo.Local.RootDifferential
import Langlands.GroupScheme.Loop.NormalizedLoops
import Langlands.GroupScheme.Loop.NeutralCosets
import Langlands.Endoscopy.ConnectedCentreBoundary
import Langlands.Ngo.Local.EndoscopicTransferPoints
import Langlands.GroupScheme.Torus.DiagonalizableFaithfullyFlat
import Langlands.GroupScheme.Torus.Relative
import Langlands.GroupScheme.SubgroupFunctor

/-! # The auxiliary homomorphism on generic cameral coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.Ngo.Cameral Multiplicative

open Langlands.GroupScheme.Loop

universe u v w

set_option maxHeartbeats 750000 in
/-- On compatible generic branches, the auxiliary embedding of the disc groups
acts on geometric loops by precomposing evaluations with character restriction. -/
def AuxiliaryLoopEvaluationStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u}), GoodCharacteristic K D.base →
    ∀ (α : toralInvariants K (datum D) →ₐ[K] toralInvariants K D.datum),
      (∀ f, (α f).val = toralMap K (Endoscopy.ConnectedCentreDatum.restrict D) f.val) →
    ∀ (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
      (J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K D.datum))))
      (J₁ : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K (datum D)))))
      [IsAffine J.toGrp.X.left] [Smooth J.toGrp.X.hom]
      [IsAffine J₁.toGrp.X.left] [Smooth J₁.toGrp.X.hom]
      (e : affinePointFunctor J.toGrp ≅ rootFunctor K D.datum)
      (e₁ : affinePointFunctor J₁.toGrp ≅ rootFunctor K (datum D)),
    let R := CommRingCat.of (PowerSeries K)
    let H := (arcGroup a J).toGrp
    let G := (arcGroup (a.comp α) J₁).toGrp
    let C := (Diagonalizable.groupScheme R (Q D)).toGrp
    ∃ (j : H ⟶ G) (p : G ⟶ C),
      Mono j.hom.hom ∧ IsSplitTorus C ∧ Smooth p.hom.hom.left ∧ Surjective p.hom.hom.left ∧
      (∀ (T : Over (Spec R)) (g : T ⟶ G.X),
        g ≫ p.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range j).carrier T) ∧
      ∀ (L : Type w) [Field L] [Algebra (LaurentSeries K) L]
        (y : LaurentSeries K ⊗[PowerSeries K] cameralAlgebra a →ₐ[LaurentSeries K] L)
        (y₁ : LaurentSeries K ⊗[PowerSeries K] cameralAlgebra (a.comp α) →ₐ[LaurentSeries K] L),
        (∀ f, y₁ (1 ⊗ₜ[PowerSeries K] cameralFunction (a.comp α) f) =
          y (1 ⊗ₜ[PowerSeries K] cameralFunction a
            (toralMap K (Endoscopy.ConnectedCentreDatum.restrict D) f))) →
        ∀ b : (loop H).obj (CommAlgCat.of (CommRingCat.of K) K),
          weilGenericEval (cameralAction (a.comp α)) (characterAction (datum D)) y₁
            (weilLoop (arcRootComparison (J := J₁) (a.comp α) e₁) (targetLoop j b)) =
          (weilGenericEval (cameralAction a) (characterAction D.datum) y
            (weilLoop (arcRootComparison (J := J) a e) b)).comp
            (Endoscopy.ConnectedCentreDatum.restrict D).toAddMonoidHom.toMultiplicative

end Langlands.Ngo.Local
