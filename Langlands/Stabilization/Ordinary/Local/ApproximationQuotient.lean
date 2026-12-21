import Langlands.Endoscopy.TwistedConjugacy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Relative torus cohomology and the local approximation quotient -/

open Langlands.Endoscopy.TwistedConjugacy

namespace Langlands.Stabilization.Ordinary.Local

universe u v w x y

/-- The finite quotient and local surjectivity in Arthur III (8.7).
The character parametrization and the compatibility at the three
identified places are explicit inputs. -/
def ApproximationQuotientStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [Finite Γ] (I : Type v) [Finite I]
    (A : Type w) [CommGroup A] [MulDistribMulAction Γ A],
    (A ≃* (I → ℂˣ)) →
    Finite (H1 Γ A) ∧
    ∀ (T : Type x) (R : Type y) [CommGroup T] [CommGroup R]
      [TopologicalSpace T] [TopologicalSpace R]
      [IsTopologicalGroup T] [IsTopologicalGroup R]
      (S : Subgroup (T × T × T × R)),
      let Q := (T × T × T × R) ⧸ S.topologicalClosure
      let q := QuotientGroup.mk' S.topologicalClosure
      ∀ (P : H1 Γ A → (Q →ₜ* ℂˣ)),
        Function.Surjective P → P (neutral Γ A) = 1 →
        (∀ a : Q, (∀ χ : Q →ₜ* ℂˣ, χ a = 1) → a = 1) →
        (∀ c, (∀ t : T, P c (q (t, 1, 1, 1)) = 1) → c = neutral Γ A) →
        (∀ c (t : T), P c (q (t, 1, 1, 1)) = P c (q (1, t, 1, 1)) ∧
          P c (q (t, 1, 1, 1)) = P c (q (1, 1, t, 1))) →
        Finite Q ∧ DiscreteTopology Q ∧
        ∃ (π : T →* Q) (ρ : R →* Q),
          Continuous π ∧ Function.Surjective π ∧ Continuous ρ ∧
          ∀ a b c r, π a * π b * π c * ρ r = q (a, b, c, r)

end Langlands.Stabilization.Ordinary.Local
