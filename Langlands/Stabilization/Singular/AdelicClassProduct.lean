import Langlands.Stabilization.Singular.AdelicClassLocalization
import Langlands.Global.GeometricAdelePatching

/-! # Restricted product of local conjugacy classes -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Global Elliptic
open Global.GeometricLocalTensor
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- Match the transported geometric point after extending the completion by
scalar extension from the global algebraic closure. -/
def MatchesAt {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (v : Place F) (c : ConjClasses (PlaceGroupPoints F G v)) : Prop :=
  ConjClasses.map (Lie.affineMap G
    (Algebra.TensorProduct.includeLeft : placeCompletion F v →ₐ[F] LocalTensor F v)) c =
  ConjClasses.mk (Lie.affineMap G
    (Algebra.TensorProduct.includeRight : AlgebraicClosure F →ₐ[F] LocalTensor F v) r.geometricPoint)

/-- In a nonempty adelic geometric class one can test the local condition in a
common extension. Exactly the matching families with finite variation occur. -/
def AdelicClassProductStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (r : SemisimpleDatum F G)
    (a : AdelicClasses F G r.geometricClass),
    (∀ (v : Place F) (c : ConjClasses (PlaceGroupPoints F G v))
      (A : Type) [CommRing A] [Algebra F A] (l : placeCompletion F v →ₐ[F] A)
      (j : AlgebraicClosure F →ₐ[F] A), Function.Injective l →
        (MatchesAt r v c ↔ ConjClasses.map (Lie.affineMap G l) c =
          ConjClasses.mk (Lie.affineMap G j r.geometricPoint))) ∧
    ∀ t : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v),
      (∃! b : AdelicClasses F G r.geometricClass, classAt b = t) ↔
        (∀ v, MatchesAt r v (t v)) ∧ {v | classAt a v ≠ t v}.Finite

end Langlands.Stabilization.Singular
