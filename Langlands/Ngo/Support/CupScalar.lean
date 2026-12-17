import Langlands.CategoryTheory.ShiftedEndUnit
import Langlands.Ngo.Support.ProperCup
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalShift

/-! # Scalars on the cup ring and compactly supported cohomology -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- Coefficients act by pullback of their degree-zero classes on the point. -/
def cupScalar : PadicAlgCl ℓ →+* cupRing ℓ X :=
  (cupPullback ℓ (toPoint X)).comp
    ((ShiftedEnd.degreeZero (𝟙_ (Db ℓ (point K).left))).comp (padicAlgClUnitEndRingHom ℓ (point K)))

/-- Include a compactly supported class on a proper scheme via the proper adjunction. -/
def compactIncl (P : Over (Spec (.of K))) [IsProper P.hom] (i : ℤ) :
    compactGroup ℓ P i →+ cupRing ℓ P :=
  (ShiftedEnd.incl (𝟙_ (Db ℓ P.left)) i).comp (properCupEquiv ℓ P i).symm.toAddMonoidHom

/-- Coefficients act centrally and naturally, compatibly with compact support for proper schemes. -/
def CupScalarStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (c : PadicAlgCl ℓ),
    (∀ (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      [IsSeparated X.hom],
      (∀ x : cupRing ℓ X, Commute (cupScalar ℓ X c) x) ∧
      ∀ (Y : Over (Spec (.of K))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
        [IsSeparated Y.hom] (h : Y ⟶ X), cupPullback ℓ h (cupScalar ℓ X c) = cupScalar ℓ Y c) ∧
    ∀ (P : Over (Spec (.of K))) [IsProper P.hom] (i : ℤ) (x : compactGroup ℓ P i),
      compactIncl ℓ P i (c • x) = cupScalar ℓ P c * compactIncl ℓ P i x

end Langlands.Ngo.Support
