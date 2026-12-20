import Langlands.GroupScheme.Loop.SpringerPicardAction
import Langlands.GroupScheme.Loop.NeutralCosets
import Langlands.GroupScheme.Loop.ModelPoints
import Langlands.GroupScheme.IntegralModel.BaseChangeHom

/-! # Geometric affine Springer points in integral cosets -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting
universe u

set_option maxHeartbeats 2400000 in
/-- The embedding of a geometric affine Springer fibre into integral cosets
intertwines twisting by a generic centralizer point with left multiplication
by its image at the reference section. -/
def SpringerCosetsStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (R : Type u) [CommRing R] [IsDomain R]
    [Algebra R (LaurentSeries K)] [IsFractionRing R (LaurentSeries K)]
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of R)) [IsIso b]
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b = Spec.algebraMap R (LaurentSeries K))
    (G : GroupScheme (Spec (CommRingCat.of (LaurentSeries K))))
    (N : IntegralModel R (LaurentSeries K) G) [Smooth N.group.X.hom],
    let B := N.baseChangeModel b hb
    letI : Smooth B.group.X.hom := N.smooth_baseChangeModel b hb
    let A : CommAlgCat (CommRingCat.of K) := CommAlgCat.of K K
    ∃ e : (rationalPoints G ⧸ N.integralPoints) ≃ Grassmannian (k := CommRingCat.of K) B.group A,
      (∀ g : rationalPoints G, e (QuotientGroup.mk g) =
        ofCoset (k := CommRingCat.of K) B.group A (QuotientGroup.mk (rationalLoopEquiv B g))) ∧
      ∀ (S : SpringerDatum (k := CommRingCat.of K) B.group) [IsSeparated S.V.hom]
        (C : Over (Spec (CommRingCat.of (PowerSeries K)))) [IsSeparated C.hom] (χ : S.V ⟶ C)
        (T : GroupScheme (Spec (CommRingCat.of (LaurentSeries K))))
        (M : IntegralModel (PowerSeries K) (LaurentSeries K) T)
        [IsCommMonObj M.group.X] [Smooth M.group.X.hom]
        (H : S.CentralizerFamily M.group χ) (f : T ⟶ G),
        (GroupScheme.baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map H.hom ≫
          B.genericIso.hom = M.genericIso.hom ≫ f →
        let D := fun z : S.fibre.toFunctor.obj A => e.symm z.val
        let κ := (picardLoop (k := CommRingCat.of K) twistedTorsorStatement M.group A).comp
          (rationalLoopEquiv M).toMonoidHom
        letI := (H.functorAction Set.univ).action A
        Function.Injective D ∧ ∀ a z, D (κ a • z) = rationalPoints.map f a • D z

end Langlands.Ngo.Counting
