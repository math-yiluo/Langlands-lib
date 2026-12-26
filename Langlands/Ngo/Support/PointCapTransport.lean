import Langlands.Ngo.Support.CoveredTraceCaps

/-! # Transport of action trace generators at a point -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Geometry.Perverse Langlands.Ngo.Counting Langlands.GroupScheme

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

/-- An intertwiner on the two inputs of a cap transports the realization
of the action trace. Only the map on the space acted upon must be invertible. -/
def PointCapTransportStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] (d : ℕ)
    (M : Over (Spec (.of K))) [IsProper M.hom] (a : SchemeAction G M)
    (H H' A A' : Db ℓ (point K).left) (c : H ⊗ A ⟶ A) (c' : H' ⊗ A' ⟶ A')
    (l : H' ⟶ H) (i : A ≅ A'),
    l ▷ A ≫ c ≫ i.hom = H' ◁ i.hom ≫ c' →
    RealizesActionTrace ℓ c' d a → RealizesActionTrace ℓ c d a

end Langlands.Ngo.Support
