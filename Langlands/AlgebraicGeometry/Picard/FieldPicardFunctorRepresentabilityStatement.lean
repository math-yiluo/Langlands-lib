import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import WeilConjectures.AlgebraicGeometry.Picard.Defs

/-! # Representability of the Picard functor of a proper scheme over a field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Picard

/-- **Representability of the Picard functor over a field** (Murre, Oort; Bosch, Lütkebohmert
and Raynaud, *Néron models*, §8.2, Theorem 3). For a field `k` and a proper morphism
`p : Y ⟶ Spec k`, the relative Picard functor `Pic_{Y/k}` (`AlgebraicGeometry.picardFunctor p`,
the fppf sheafification of `T ↦ Pic (Y ×_k T)`) is represented by a separated scheme locally of
finite type over `k`. -/
def FieldPicardFunctorRepresentabilityStatement : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) (p : Y ⟶ Spec (.of k)), IsProper p →
    ∃ Q : Over (Spec (.of k)), IsSeparated Q.hom ∧ LocallyOfFiniteType Q.hom ∧
      Nonempty ((picardFunctor p).obj.RepresentableBy Q)

end Langlands.AlgebraicGeometry.Picard
