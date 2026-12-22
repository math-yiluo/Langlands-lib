import Langlands.Geometry.Perverse.MiddleAmplitude
import Mathlib.RingTheory.Idempotents

/-! # Lifting cohomological projectors on the geometric complex -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- An endomorphism invisible on all perverse degrees is nilpotent. An
endomorphism which acts idempotently there can be corrected by a polynomial
and split. The correction preserves each idempotent ordinary action too. -/
def PerverseProjectorStatement : Prop :=
  ∀ (K : Type u) [Field K], IsFiniteOrGeometric K →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar K ≠ ℓ →
  ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] (p : X ⟶ Spec (.of K))
    [LocallyOfFiniteType p] [QuasiCompact p] (h : HasMiddleCut ℓ X 0)
    (A : Db ℓ X) (e : End A),
    let P := fun n => (perverseCohomology ℓ X h n).mapEnd A
    let H := fun n => (ordinary ℓ X n).mapEnd A
    ((∀ n, P n e = 0) → IsNilpotent e) ∧
    ((∀ n, IsIdempotentElem (P n e)) →
      ∃ (m : ℕ) (B : Db ℓ X) (r : Retract B A),
        (e - e ^ 2) ^ (m + 1) = 0 ∧
        End.of (r.r ≫ r.i) = 1 - (1 - e ^ (m + 1)) ^ (m + 1) ∧
        (∀ n, P n (End.of (r.r ≫ r.i)) = P n e) ∧
        ∀ n, IsIdempotentElem (H n e) → H n (End.of (r.r ≫ r.i)) = H n e)

end Langlands.Ngo.Support
