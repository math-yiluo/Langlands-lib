import Langlands.Ngo.PrincipalAction
import Langlands.Ngo.PrincipalBorel

/-! # The Borel decomposition and the dimensions of the principal centralizer -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

/-- The degree `n` part of the Lie centralizer of the pinned sum. -/
def principalCentralizerGrade {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (n : ℤ) : Submodule k (Additive (lieKernel G k)) :=
  principalGrade p n ⊓ principalCentralizer p

/-- The direct sum of Ngô §1.2, with the injectivity on the unipotent Lie algebra,
the graded summands and their dimensions, including the central directions. -/
def PrincipalBorelStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    let F := LieAlgebra.ad k _ (principalMinus p)
    (principalUnipotentLie p).map F ⊔ principalCentralizer p = principalBorelLie p ∧
    Disjoint ((principalUnipotentLie p).map F) (principalCentralizer p) ∧
    Disjoint (principalUnipotentLie p) (LinearMap.ker F) ∧
    principalCentralizer p = (⨆ n : ℕ, principalCentralizerGrade p n) ∧
    Module.finrank k (principalCentralizer p) = Module.finrank ℤ (characterLattice p.torus) ∧
    (∀ n : ℤ, n < 0 → principalCentralizerGrade p n = ⊥) ∧
    ∀ n : ℤ, 0 ≤ n →
      (principalGrade p (n + 1)).map F ⊔ principalCentralizerGrade p n = principalGrade p n ∧
      Disjoint ((principalGrade p (n + 1)).map F) (principalCentralizerGrade p n) ∧
      Module.finrank k (principalCentralizerGrade p n) + Module.finrank k (principalGrade p (n + 1)) =
        Module.finrank k (principalGrade p n)

end Langlands.Ngo
