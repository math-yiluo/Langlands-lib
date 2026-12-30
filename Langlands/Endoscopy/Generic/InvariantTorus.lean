import Langlands.Endoscopy.TransferFactor.InvariantQuotient
import Langlands.GroupScheme.Reductive.Semisimple

/-! # The quotient torus for a pair of maximal tori -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open scoped _root_.CategoryTheory.MonObj
universe u

/-- A pair of maximal tori in a semisimple group admits a quotient by
the antidiagonal center with the specified geometric point presentation. -/
def InvariantTorusStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (j : T'.toGrp ⟶ G),
    IsSemisimple G → IsMaximalTorus i → IsMaximalTorus j →
    ∃ (U : CommGroupScheme (Spec (CommRingCat.of F))) (l : T ⟶ U) (r : T' ⟶ U),
      IsInvariantQuotient F K i j l r

end Langlands.Endoscopy.Generic
