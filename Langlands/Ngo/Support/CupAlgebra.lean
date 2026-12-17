import Langlands.Ngo.Support.CupScalar
import Mathlib.Algebra.DirectSum.Module

/-! # The total proper comparison over the coefficient field -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped DirectSum
open Langlands.Ngo.Counting

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- Total cohomology with compact supports and its existing coefficient action. -/
abbrev compactTotal := ⨁ i : ℤ, (compactGroup ℓ X i : Type _)

/-- The sum over all degrees of the inverse proper comparisons. -/
def properTotalEquiv (P : Over (Spec (.of K))) [IsProper P.hom] :
    compactTotal ℓ P ≃+ cupRing ℓ P :=
  DirectSum.congrAddEquiv fun i => (properCupEquiv ℓ P i).symm

variable {X} {Y : Over (Spec (.of K))}
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- Proper pullback on the total compactly supported cohomology. -/
def compactTotalMap (h : Y ⟶ X) [IsProper h.left] :
    compactTotal ℓ X →ₗ[PadicAlgCl ℓ] compactTotal ℓ Y :=
  DirectSum.lmap fun i => compactMap ℓ i h

/-- The cup algebra, finiteness and naturality of the total proper comparison,
and invariance under finite universal homeomorphisms. -/
def CupAlgebraStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)],
    (∀ (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      [IsSeparated X.hom], ∃ _a : Algebra (PadicAlgCl ℓ) (cupRing ℓ X),
        algebraMap (PadicAlgCl ℓ) (cupRing ℓ X) = cupScalar ℓ X) ∧
    ∀ (P : Over (Spec (.of K))) [IsProper P.hom],
      (∀ [Algebra (PadicAlgCl ℓ) (cupRing ℓ P)],
        algebraMap (PadicAlgCl ℓ) (cupRing ℓ P) = cupScalar ℓ P →
        (∀ (c : PadicAlgCl ℓ) (x : compactTotal ℓ P),
          properTotalEquiv ℓ P (c • x) = c • properTotalEquiv ℓ P x) ∧
        (IsSepClosed K → Module.Finite (PadicAlgCl ℓ) (cupRing ℓ P))) ∧
      ∀ (Q : Over (Spec (.of K))) [IsProper Q.hom] (h : Q ⟶ P) [IsProper h.left],
        (∀ x : compactTotal ℓ P, cupPullback ℓ h (properTotalEquiv ℓ P x) =
          properTotalEquiv ℓ Q (compactTotalMap ℓ h x)) ∧
        (IsSepClosed K → IsFinite h.left → IsUniversalHomeomorphism h.left →
          Function.Bijective (cupPullback ℓ h))

end Langlands.Ngo.Support
