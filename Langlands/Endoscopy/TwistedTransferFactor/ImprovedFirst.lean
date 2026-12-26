import Langlands.Endoscopy.TwistedTransferFactor.RefinedSplitting
import Langlands.Endoscopy.TwistedTransferFactor.Absolute

/-! # The improved first term of the twisted transfer factor -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor LocalDuality FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]


namespace SplittingFrame

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : GaloisPinningData F (AlgebraicClosure F) G} {α : G ≅ G} {B : TwistedPinning d α}
  {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F (AlgebraicClosure F) T → (AlgebraicClosure F)ˣ}
  (X : SplittingFrame B θ i a) {j : S ⟶ T}

/-- Select the class of the diagonal path lifted to the fixed torus. -/
def refinedClass (j : S ⟶ T) : TorusH1 F (AlgebraicClosure F) S := Classical.epsilon (X.IsRefinement j)

/-- The splitting term of KS §3.4 at the fixed dual point `κ`. -/
def term (m : Model (AlgebraicClosure F) θ j) (κ : fixedDual (torusAction F (AlgebraicClosure F) S)) : SplittingTerm F :=
  ⟨S, m.fixedTorus, κ, X.refinedClass j⟩

end SplittingFrame

/-- The improved first term is independent of frame and natural under maps of fixed
models. When the dual point extends to a fixed point of the ambient dual torus, the
value can also be computed using the ordinary splitting class in the ambient torus. -/
def ImprovedFirstStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F (AlgebraicClosure F) G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G}
    {a : splitCharacters F (AlgebraicClosure F) T → (AlgebraicClosure F)ˣ}
    (X : SplittingFrame B θ i a) {j : S ⟶ T} (m : Model (AlgebraicClosure F) θ j)
    (κ : fixedDual (torusAction F (AlgebraicClosure F) S)),
    B.GaloisEquivariant ∧ X.IsRefinement j (X.refinedClass j) ∧
    (∀ Y : SplittingFrame B θ i a, X.term m κ = Y.term m κ) ∧
    (∀ v, HasTorusValue F (AlgebraicClosure F) S κ (X.refinedClass j) v ↔
      (X.term m κ).value = v) ∧
    (∀ {U : CommGroupScheme (Spec (CommRingCat.of F))} {k : U ⟶ T}
      (n : Model (AlgebraicClosure F) θ k) (f : S ⟶ U), f ≫ k = j →
      ∀ κ', IsDualPullback F (AlgebraicClosure F) f κ κ' →
        torusH1Map F (AlgebraicClosure F) f (X.refinedClass j) = X.refinedClass k ∧
        (X.term m κ).value = (X.term n κ').value) ∧
    ∀ κ', IsDualPullback F (AlgebraicClosure F) j κ κ' →
      ∃ c, IsSplittingInvariant d i a c ∧
        HasTorusValue F (AlgebraicClosure F) T κ' c (X.term m κ).value

end Langlands.Endoscopy.TwistedTransferFactor
