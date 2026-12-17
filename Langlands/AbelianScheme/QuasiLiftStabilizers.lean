import Langlands.AbelianScheme.Basic
import Langlands.GroupScheme.AffineStabilizers

/-! # Finite stabilizers for a quasi-lift of an abelian quotient -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands

/-- The scheme-theoretic stabilizer over each geometric point is finite over
its field of definition. This allows nonreduced stabilizers. -/
def GroupScheme.SchemeAction.HasFiniteStabilizers {S : Scheme.{u}} {G : GroupScheme S}
    {X : Over S} (b : GroupScheme.SchemeAction G X) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ X.left),
    IsFinite (pullback.snd (GroupScheme.ActionStabilizer.stabProj b).left x)

/-- A quasi-lift is finite and restricts actions with affine geometric
stabilizers to actions with finite geometric stabilizers. -/
def AbelianScheme.QuasiLiftStabilizersStatement : Prop :=
  ∀ (k : Type u) [Field k] (P : CommGroupScheme (Spec (.of k)))
    (A : AbelianScheme (Spec (.of k))) (q : P ⟶ A.toCommGroupScheme)
    (N : ℕ) (a : A.toCommGroupScheme ⟶ P), 0 < N → a ≫ q = N • 𝟙 A.toCommGroupScheme →
    IsFinite (CommGroupScheme.hom a) ∧
      ∀ (X : Over (Spec (.of k))) (b : GroupScheme.SchemeAction P.toGrp X),
        b.HasAffineStabilizers → (b.restrict (CommGroupScheme.groupHom a)).HasFiniteStabilizers

end Langlands
