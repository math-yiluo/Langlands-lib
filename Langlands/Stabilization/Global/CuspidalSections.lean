import Langlands.Stabilization.Global.LocalCuspidal

/-! # Common cuspidal values from sections and finite orbits of twist parameters -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Global

universe i r k z y

namespace LocalFamily.Expansion.Rows
variable {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
    (R : LocalFamily.Expansion.Rows.{i,r,y,k,z} P)

/-- Bounded sections of ordinary orbital quotients. The reference and
occurrence traces descend separately, as do the stable evaluations. -/
structure Quotients where
  kernel : ∀ m, Submodule ℂ (A.Q m)
  stable : ∀ m, (A.Q m ⧸ kernel m) →ₗ[ℂ] (A.regular m → ℂ)
  reference : ∀ m, R.O m → (A.Q m ⧸ kernel m) →ₗ[ℂ] ℂ
  occurrence : ∀ j, (A.Q (R.ambient j) ⧸ kernel (R.ambient j)) →ₗ[ℂ] ℂ
  stable_eq : ∀ m f, stable m ((kernel m).mkQ f) = (A.row m).stable f
  reference_eq : ∀ m a f, reference m a ((kernel m).mkQ f) = (R.basis m a).value f
  occurrence_eq : ∀ j f, occurrence j ((kernel (R.ambient j)).mkQ f) =
    (R.lift j).value (R.descend j f)
  bound : A.Bound
  allowed : ∀ m, Submodule ℂ (A.Q m ⧸ kernel m)
  representatives : ∀ m, ∀ q ∈ allowed m, ∃ f : A.Q m, (kernel m).mkQ f = q ∧
    ∀ x : A.H m, (fun u : A.K m => f.val (u.val⁻¹ * x)) ∈ bound.coeff m ∧
      (fun u : A.K m => f.val (x * u.val)) ∈ bound.coeff m
  compatible : Submodule ℂ (∀ m, A.regular m → ℂ)
  image : ∀ g ∈ compatible, ∃ f : A.tests, ∀ m, (A.row m).transfer f = g m

/-- On one Levi, a space of cuspidal transforms in the bounded quotient
image, stable under orbit sums of a point-separating algebra. -/
structure CuspidalChart (o : R.Orbit) where
  Q : R.Quotients
  functions : Submodule ℂ (R.Orbit → ℂ)
  support : ∀ φ ∈ functions, ∀ t : R.Orbit, t.1 ≠ o.1 → φ t = 0
  extend : ∀ φ ∈ functions, ∃ q : ∀ m, A.Q m ⧸ Q.kernel m,
    (∀ m, q m ∈ Q.allowed m) ∧ (fun m => Q.stable m (q m)) ∈ Q.compatible ∧
    (∀ a, Q.reference o.1 a (q o.1) = φ ⟨o.1,a⟩) ∧
    ∀ j, Q.occurrence j (q (R.ambient j)) = φ (R.orbit j)
  seed : R.Orbit → ℂ
  mem : seed ∈ functions
  nonzero : seed o ≠ 0
  Point : Type
  fibre : R.Orbit → Finset Point
  present : (fibre o).Nonempty
  disjoint : ∀ t : R.Orbit, t.1 = o.1 → t ≠ o → seed t ≠ 0 → Disjoint (fibre o) (fibre t)
  algebra : Subalgebra ℂ (Point → ℂ)
  separates : ∀ a b : Point, a ≠ b → ∃ f ∈ algebra, f a ≠ f b
  multiply : ∀ f ∈ algebra, ∀ φ ∈ functions,
    (fun t => ∑ p ∈ fibre t, f p) * φ ∈ functions

end LocalFamily.Expansion.Rows

/-- Finite twist orbits can be separated on the cuspidal image, preserving
the bound through passage to compatible representatives. -/
def CuspidalSectionsStatement : Prop :=
  (∀ {T : Type} (U : Subalgebra ℂ (T → ℂ)),
    (∀ a b : T, a ≠ b → ∃ f ∈ U, f a ≠ f b) →
    ∀ C D : Finset T, C.Nonempty → Disjoint C D →
      ∃ f ∈ U, (∑ p ∈ C, f p) ≠ ∑ p ∈ D, f p) ∧
  ∀ {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
    (R : LocalFamily.Expansion.Rows.{i,r,y,k,z} P),
    (∀ o : R.Orbit, Nonempty (R.CuspidalChart o)) → R.Separates

end Langlands.Stabilization.Global
