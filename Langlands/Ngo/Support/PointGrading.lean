import Langlands.Geometry.Perverse.Basic
import WeilConjectures.TraceFormula.PointTrace

/-! # Morphisms out of bounded constructible complexes at a geometric point -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- A map to the shifted unit pairs degree `-i` with the coefficient field. -/
def pointEvaluation (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (P : Db ℓ (point K).left) (i : ℤ)
    (f : P.obj ⟶ shiftedUnit ℓ K i) :
    (gradedHom ℓ K i).obj P.obj →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ :=
  (shiftedUnitEquiv ℓ K i).symm.toLinearMap.comp ((gradedHom ℓ K i).map f).hom

/-- Maps out of a bounded constructible object are equivalent to arbitrary families
of linear maps on the graded pieces. Maps to a single shift give exactly the dual
of that graded piece. -/
def PointGradingStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (P : Db ℓ (point K).left),
    (∀ Y : DerivedCategory (PointMod ℓ K), Function.Bijective
      (fun f : P.obj ⟶ Y => fun i : ℤ => (gradedHom ℓ K i).map f)) ∧
    ∀ i, Function.Bijective (pointEvaluation ℓ K P i)

end Langlands.Ngo.Support
