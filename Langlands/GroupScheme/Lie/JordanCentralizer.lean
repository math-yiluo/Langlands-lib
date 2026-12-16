import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.Lie.SemisimpleElement
import Langlands.GroupScheme.Lie.FieldAlgebraLie

/-! # The centralizer of a Lie element with given Jordan decomposition -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie

/-- A commuting sum of semisimple and nilpotent tangent vectors has the
intersection of their scheme-theoretic centralizers as centralizer. -/
def JordanCentralizerStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (S N : Additive (lieKernel G k)),
    IsSemisimpleElement G S.toMul →
    (∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)), IsNilpotent (ρ.tangentMatrix k N.toMul)) →
    ⁅S, N⁆ = 0 →
    elementCentralizer G (S + N).toMul =
      elementCentralizer G S.toMul ⊓ elementCentralizer G N.toMul

end Langlands.GroupScheme.Lie

#check Langlands.GroupScheme.Lie.JordanCentralizerStatement
#print axioms Langlands.GroupScheme.Lie.JordanCentralizerStatement
