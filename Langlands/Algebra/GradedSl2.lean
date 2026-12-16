import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection

/-! # Even weights of a bounded graded sl₂ action -/

universe u v

namespace Langlands.Algebra

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-- Operators of degrees one and minus one whose commutator acts by twice the degree.
The grading is supported between `-d` and `d`. -/
structure IsGradedSl2 (A : ℤ → Submodule k V) (E F : Module.End k V) (d : ℕ) : Prop where
  total : iSup A = ⊤
  independent : iSupIndep A
  bounded : ∀ n : ℤ, d < n.natAbs → A n = ⊥
  raise : ∀ (n : ℤ) (x : V), x ∈ A n → E x ∈ A (n + 1)
  lower : ∀ (n : ℤ) (x : V), x ∈ A n → F x ∈ A (n - 1)
  comm : ∀ (n : ℤ) (x : V), x ∈ A n → E (F x) - F (E x) = (2 * (n : k)) • x

/-- Complete reducibility for the pair of generators. Invariance under them implies
invariance under their commutator. -/
def Sl2CompletelyReducible (E F : Module.End k V) : Prop :=
  ∀ W : Submodule k V, W.map E ≤ W → W.map F ≤ W →
    ∃ W' : Submodule k V, IsCompl W W' ∧ W'.map E ≤ W' ∧ W'.map F ≤ W'

/-- The local splitting at each nonnegative height, injectivity off the middle
in the indicated directions, and the highest vector subspace. -/
def GradedSl2SplittingStatement : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (A : ℤ → Submodule k V) (E F : Module.End k V) (d : ℕ),
    IsGradedSl2 A E F d → (ringChar k = 0 ∨ 2 * d < ringChar k) →
    (∀ n : ℤ, 0 < n → Disjoint (A n) (LinearMap.ker F)) ∧
    (∀ n : ℤ, n < 0 → Disjoint (A n) (LinearMap.ker E)) ∧
    (∀ n : ℤ, 0 ≤ n →
      (A (n + 1)).map F ⊔ (A n ⊓ LinearMap.ker E) = A n ∧
      Disjoint ((A (n + 1)).map F) (LinearMap.ker E)) ∧
    LinearMap.ker E = ⨆ n : ℕ, A n ⊓ LinearMap.ker E ∧
    Module.finrank k (LinearMap.ker E) = Module.finrank k (A 0)

/-- Complete reducibility in the same range, including the trivial action. -/
def GradedSl2SemisimplicityStatement : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (A : ℤ → Submodule k V) (E F : Module.End k V) (d : ℕ),
    IsGradedSl2 A E F d → (ringChar k = 0 ∨ 2 * d < ringChar k) →
    Sl2CompletelyReducible E F

end Langlands.Algebra
