import Langlands.Ngo.Support.CupScalar
import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # The internal grading of the cup ring -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- The subspaces are exactly the images of the individual shifted Hom groups. -/
def IsCupGrading (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [Algebra (PadicAlgCl ℓ) (cupRing ℓ X)]
    (H : ℤ → Submodule (PadicAlgCl ℓ) (cupRing ℓ X)) : Prop :=
  ∀ i x, x ∈ H i ↔ ∃ y : cupGroup ℓ X i, ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) i y = x

/-- The cup algebra is graded by cohomological degree, compatibly with pullback
and the degreewise comparison on proper schemes. -/
def CupGradingStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)],
    (∀ (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
        [IsSeparated X.hom] [Algebra (PadicAlgCl ℓ) (cupRing ℓ X)],
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ X) = cupScalar ℓ X →
      (∃ H, IsCupGrading ℓ X H) ∧
      ∀ H, IsCupGrading ℓ X H → Nonempty (GradedAlgebra H) ∧
        ∀ (Y : Over (Spec (.of K))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
          [IsSeparated Y.hom] [Algebra (PadicAlgCl ℓ) (cupRing ℓ Y)]
          (h : Y ⟶ X) (J), IsCupGrading ℓ Y J →
          ∀ i x, x ∈ H i → cupPullback ℓ h x ∈ J i) ∧
    ∀ (P : Over (Spec (.of K))) [IsProper P.hom] [Algebra (PadicAlgCl ℓ) (cupRing ℓ P)],
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ P) = cupScalar ℓ P →
      ∀ H, IsCupGrading ℓ P H → ∀ i, ∃ e : compactGroup ℓ P i ≃ₗ[PadicAlgCl ℓ] H i,
        ∀ x, (e x : cupRing ℓ P) = compactIncl ℓ P i x

end Langlands.Ngo.Support
