import Langlands.AlgebraicGeometry.IndSchemePresentation.StageBound
import Langlands.GroupScheme.Loop.CosetComparison

/-! # Disc sections and loop representatives over a product of fields -/

universe u
open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

open Langlands.IndSchemePresentation

/-- A family of integral loops assembles over a product ring, and a framed
class over that ring has a loop representative. Maps on the punctured disc
into a separated target are determined by evaluation at every coordinate. -/
def SequenceLoopsStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K],
    let k := CommRingCat.of K
    let S := Spec (CommRingCat.of (PowerSeries K))
    let A := CommAlgCat.of K K
    let R := CommAlgCat.of K (ℕ → K)
    (∀ (G : GroupScheme S) [Smooth G.X.hom] [IsAffineHom G.X.hom],
      Function.Bijective (ofCoset (k := k) G R) ∧
      Function.Surjective (fun g : (positive (k := k) G).obj R =>
        fun i : ℕ => (positive (k := k) G).map (sequenceEval K i) g :
          (positive (k := k) G).obj R → ℕ → (positive (k := k) G).obj A)) ∧
    ∀ (V : Over S) [IsSeparated V.hom] (f g : puncturedSpec (k := k) R ⟶ V),
      (∀ i, puncturedSpecMap (sequenceEval K i) ≫ f = puncturedSpecMap (sequenceEval K i) ≫ g) →
        f = g

end Langlands.GroupScheme.Loop
