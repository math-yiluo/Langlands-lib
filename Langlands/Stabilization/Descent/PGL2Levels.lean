import Langlands.Stabilization.Descent.PGL2Scalar
import Langlands.Stabilization.Descent.ParameterPlaces
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # Good reduction and the omitted levels for the involution -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableCorrespondence Input.Parameters GroupScheme
open scoped CategoryTheory.MonObj

namespace PGL2Involution

abbrev primeOf : FinitePlace ℚ ≃ Primes := Rat.HeightOneSpectrum.primesEquiv

/-- Match a finite product of local tests with the global set of places. -/
def Covers (V : Finset (Place ℚ)) (S : Finset Primes) : Prop :=
  (∀ v : InfinitePlace ℚ, Sum.inl v ∈ V) ∧
    ∀ v : FinitePlace ℚ, Sum.inr v ∈ V ↔ primeOf v ∈ S

/-- A root of an ordinary rank-one parameter reads the ratio of the two
opposite eigenvalues of the trace-zero determinant-one lift. -/
def EigenRatio (v : FinitePlace ℚ) (z : LocalBar v) : Prop :=
  ∃ a b : LocalBar v, a + b = 0 ∧ a * b = 1 ∧ z = a / b

variable {V : Finset (Place ℚ)} {A : Input ℚ V} {P : A.Parameters}

/-- Coordinates for the hyperspecial level and local parameter maps.
They identify the standard matrix model and specify how its roots are read. -/
def StandardOutside (R : P.Outside) (x : P.Param) : Prop :=
  ∀ (v : FinitePlace ℚ) (hv : (Sum.inr v : Place ℚ) ∉ V),
    (∀ z b, R.RootValue v x z b → EigenRatio v z) ∧
    ∃ (j : PGL2 (FieldAt (primeOf v)) ≃*
      rationalPoints (atCompletion A.X.space (.inr v)).group)
      (a : (atCompletion A.X.space (.inr v)).Point),
      (∀ g, integralAt (primeOf v) g → j (Matrix.ProjGenLinGroup.mk g) ∈ A.levelSet v hv) ∧
      j (epsilon _) = a.val ∧
      R.chi v ⟨_, Set.mem_range_self a⟩ = (R.restriction v).onStab x

end PGL2Involution

open PGL2Involution

/-- Enlarge the bad set at will. At the remaining places the ordinary roots
pass the unit tests and the standard integral representative supplies the level. -/
def PGL2LevelsStatement : Prop :=
  (∀ (bad : Finset (Place ℚ)) (N : ℕ), ∃ (V : Finset (Place ℚ)) (S : Finset Primes),
    bad ⊆ V ∧ Covers V S ∧ ∀ p : Primes, p.val ≤ max 5 (N + 1) → p ∈ S) ∧
  (∀ p : Primes, integralAt p (M (FieldAt p))) ∧
  (∀ v : FinitePlace ℚ, (primeOf v).val ≠ 2 →
    (∀ i : LocalBar v, i ^ 2 = -1 → ∀ σ ∈ Endoscopy.Global.inertia v,
      (show LocalBar v ≃ₐ[Geometric.AtPlace ℚ (.inr v)] LocalBar v from σ) i = i) ∧
    ∀ z, EigenRatio v z → z = -1 ∧ ∀ b, GoodRoot v z b) ∧
  ∀ {V : Finset (Place ℚ)} {A : Input ℚ V} {P : A.Parameters} (R : P.Outside)
    (x : P.Param) (S : Finset Primes), Covers V S → (⟨2, Nat.prime_two⟩ : Primes) ∈ S →
    StandardOutside R x → R.GoodLevel x

end Langlands.Stabilization.Descent
