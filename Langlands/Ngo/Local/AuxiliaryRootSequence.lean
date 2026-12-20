import Langlands.Endoscopy.ConnectedCentreBoundary
import Langlands.Ngo.CameralScalarCover

/-! # The auxiliary sequence on cameral root functors -/

noncomputable section
open CategoryTheory Langlands.GroupScheme
open scoped TensorProduct

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.Ngo.Cameral Multiplicative

universe u v

/-- Exactness on affine tests at the pulled-back auxiliary root group.
The projection receives a lift of the torus map induced by the inclusion
of the root lattice in the full character lattice. -/
def AuxiliaryRootSequenceStatement : Prop :=
  ∀ (K : Type u) [Field K] (D : BasedDatum.{v,u,u}), GoodCharacteristic K D.base →
    ∀ (α : toralInvariants K (datum D) →ₐ[K] toralInvariants K D.datum),
      (∀ f, (α f).val = toralMap K (Endoscopy.ConnectedCentreDatum.restrict D) f.val) →
    let F := parameterTest α.toRingHom
    let J := rootFunctor K D.datum
    let J₁ := F ⋙ rootFunctor K (datum D)
    let T := Diagonalizable.functor (CommRingCat.of (toralInvariants K D.datum)) D.X
    let C := Diagonalizable.functor (CommRingCat.of (toralInvariants K D.datum)) (Q D)
    ∃ (i : J ⟶ J₁) (p : J₁ ⟶ C) (s : T ⟶ J₁), ∀ A : Test K D.datum,
      Function.Injective (i.app A) ∧
      (∀ b, p.app A b = 1 ↔ ∃ a, i.app A a = b) ∧
      (∀ (χ : Multiplicative D.X →* Aˣ) (q : Q D),
        (show Multiplicative (Q D) →* Aˣ from p.app A (s.app A χ)) (ofAdd q) = χ (ofAdd q.val)) ∧
      ∃ e : coverRing K (datum D) (F.obj A) ≃+* coverRing K D.datum A,
        (∀ (f : toralAlgebra K (X D)) (z : F.obj A),
          e (f ⊗ₜ[toralInvariants K (datum D)] z) =
            toralMap K (Endoscopy.ConnectedCentreDatum.restrict D) f ⊗ₜ[toralInvariants K D.datum]
              (show A from z)) ∧
        (∀ (a : rootPoints K D.datum A) (x : X D),
          let b : rootPoints K (datum D) (F.obj A) := i.app A a
          e (b.val.val (ofAdd x) : coverRing K (datum D) (F.obj A)) =
            (a.val.val (ofAdd (Endoscopy.ConnectedCentreDatum.restrict D x)) : coverRing K D.datum A)) ∧
        (∀ (b : rootPoints K (datum D) (F.obj A)) (q : Q D),
          let χ : Multiplicative (Q D) →* Aˣ := p.app A b
          e (b.val.val (ofAdd (quotientChars D q)) : coverRing K (datum D) (F.obj A)) =
            (1 : toralAlgebra K D.X) ⊗ₜ[toralInvariants K D.datum] (χ (ofAdd q) : A))

end Langlands.Ngo.Local
