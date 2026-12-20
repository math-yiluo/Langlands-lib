import Langlands.Endoscopy.ConnectedCentreBoundary
import Langlands.Ngo.Local.EndoscopicTransferPoints
import Langlands.GroupScheme.Torus.DiagonalizableFaithfullyFlat
import Langlands.GroupScheme.Torus.Relative
import Langlands.GroupScheme.SubgroupFunctor

/-! # The auxiliary centralizer sequence on the formal disc -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.Ngo.Cameral Multiplicative

universe u v

set_option maxHeartbeats 750000 in
/-- The two smooth centralizers in cameral coordinates over an arc are
linked by an exact sequence with split torus quotient. -/
def AuxiliaryGroupSequenceStatement : Prop :=
  ∀ (K : Type u) [Field K] (D : BasedDatum.{v,u,u}), GoodCharacteristic K D.base →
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
      ∀ A : CommAlgCat.{u} R,
      let B := (arcTest a).obj A
      let B₁ := (arcTest (a.comp α)).obj A
      ∃ c : coverRing K (datum D) B₁ ≃+* coverRing K D.datum B,
        (∀ (f : toralAlgebra K (X D)) (z : B₁),
          c (f ⊗ₜ[toralInvariants K (datum D)] z) =
            toralMap K (Endoscopy.ConnectedCentreDatum.restrict D) f ⊗ₜ[toralInvariants K D.datum]
              (show B from z)) ∧
        (∀ (x : affinePoints H A) (m : X D),
          let y : rootPoints K D.datum B := (arcRootIso (M := J) a e).hom.app A x
          let y₁ : rootPoints K (datum D) B₁ :=
            (arcRootIso (M := J₁) (a.comp α) e₁).hom.app A (x ≫ j.hom.hom)
          c (y₁.val.val (ofAdd m) : coverRing K (datum D) B₁) =
            (y.val.val (ofAdd (Endoscopy.ConnectedCentreDatum.restrict D m)) :
              coverRing K D.datum B)) ∧
        (∀ (x : affinePoints G A) (q : Q D),
          let y₁ : rootPoints K (datum D) B₁ :=
            (arcRootIso (M := J₁) (a.comp α) e₁).hom.app A x
          let χ : Multiplicative (Q D) →* Bˣ :=
            Corepresented.affinePointsEquiv _ (Diagonalizable.grpCorepresentation R (Q D)) A
              (x ≫ p.hom.hom)
          c (y₁.val.val (ofAdd (quotientChars D q)) : coverRing K (datum D) B₁) =
            (1 : toralAlgebra K D.X) ⊗ₜ[toralInvariants K D.datum] (χ (ofAdd q) : B))

end Langlands.Ngo.Local
