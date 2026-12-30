import Langlands.Stabilization.Ordinary.Local.AdjointTwistComparison
import Langlands.Endoscopy.Rigid.Global.TwistCompletion
import Langlands.GroupScheme.LocalGroupIsoBaseChangeEquivalence

/-! # Completion of the coordinates of an adjoint twist -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.GroupScheme.GaloisPointComparison Langlands.Galois
open Langlands.Endoscopy.Rigid Langlands.Endoscopy.Rigid.Global
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- Restrict the cocycle along the decomposition map and extend its values to the
actual base change of the group. -/
noncomputable def completionCocycle {F : Type u} [Field F] [NumberField F]
    (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)
    {A : GroupScheme (Spec (CommRingCat.of F))}
    (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F)
      (A.affinePoints (CommAlgCat.of F (AlgebraicClosure F)))) :
    TwistedConjugacy.Cocycle Gal(AlgebraicClosure (Completion v)/Completion v)
      ((baseChanged F (Completion v) A).affinePoints
        (CommAlgCat.of (Completion v) (AlgebraicClosure (Completion v)))) :=
  ⟨fun σ => localizePoint ιF v A (a.val (decomp ιF v σ)), by
    intro σ τ
    dsimp only
    rw [map_mul, a.property, map_mul, localizePoint_smul]⟩

/-- Scalar extension of a chart along the chosen embedding of algebraic closures. -/
noncomputable def completionChart {F : Type u} [Field F] [NumberField F]
    (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    (e : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) G) :
    baseChanged (Completion v) (AlgebraicClosure (Completion v)) (baseChanged F (Completion v) H) ≅
      baseChanged (Completion v) (AlgebraicClosure (Completion v)) (baseChanged F (Completion v) G) :=
  (completedIso ιF v (LocalGroupIso.ofBaseChangeIso (G := G) (H := H)
    (U := pointTest F (AlgebraicClosure F)) e.symm)).toBaseChangeIso.symm

/-- The completed chart has the localized twisting cocycle and carries along
any matching pair of group morphisms, in particular maximal torus embeddings. -/
def AdjointTwistCompletionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F)
      (A.affinePoints (CommAlgCat.of F (AlgebraicClosure F))))
    (H : GroupScheme (Spec (CommRingCat.of F)))
    (e : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) G),
    IsConnectedReductive H → IsAdjointTwist F (AlgebraicClosure F) hq a H e →
    (IsLocallyConstant a.val → IsLocallyConstant (completionCocycle ιF v a).val) ∧
    (∃ hqv : IsAdjointQuotient (atCompletion v q),
      IsAdjointTwist (Completion v) (AlgebraicClosure (Completion v)) hqv
        (completionCocycle ιF v a) (baseChanged F (Completion v) H) (completionChart ιF v e)) ∧
    ∀ (T : GroupScheme (Spec (CommRingCat.of F))) (i : T ⟶ G) (j : T ⟶ H),
      let B := GroupScheme.baseChange (baseMap F (AlgebraicClosure F))
      let C := GroupScheme.baseChange (baseMap (Completion v) (AlgebraicClosure (Completion v)))
      B.map j ≫ e.hom = B.map i →
        C.map (atCompletion v j) ≫ (completionChart ιF v e).hom = C.map (atCompletion v i)

end Langlands.Stabilization.Ordinary.Local
