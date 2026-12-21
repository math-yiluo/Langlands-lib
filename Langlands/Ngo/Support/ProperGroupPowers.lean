import Langlands.Ngo.Support.FiberPushDuality
import Langlands.Ngo.Support.GroupCupExterior

/-! # Integer powers on proper group fibres -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open Langlands.Geometry.Perverse Langlands.CategoryTheory

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- The power map on a proper connected smooth group with a nonvanishing
cup power acts by the expected scalar on cohomology and compact homology. -/
def ProperGroupPowersStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] [ConnectedSpace G.X.left]
    (d : ℕ) [SmoothOfRelativeDimension d G.X.hom],
    (∃ L : cupGroup ℓ G.X 2, (ShiftedEnd.incl (𝟙_ (Db ℓ G.X.left)) 2 L) ^ d ≠ 0) →
    ∀ n : ℤ, n ≠ 0 →
      let f := (𝟙 G.X) ^ n
      (∀ (i : ℤ) (x : cupGroup ℓ G.X i), cupMap ℓ i f x =
        fiberScalar ℓ G.X ((n : PadicAlgCl ℓ) ^ i) ≫ x) ∧
      ∀ v : fiberHomologyComplex ℓ G.X d ⟶ fiberHomologyComplex ℓ G.X d,
        IsHomologyPush ℓ (comp_toPoint f) d d v ↔
          ∀ (i : ℤ) (z : fiberHomology ℓ G.X d i),
            ((gradedHom ℓ K i).map v.hom).hom z = (n : PadicAlgCl ℓ) ^ i • z

end Langlands.Ngo.Support
