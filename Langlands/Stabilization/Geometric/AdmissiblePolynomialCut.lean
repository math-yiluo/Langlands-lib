import Langlands.Stabilization.Geometric.Admissibility

/-! # A finite-place cutoff for admissibility of Weyl polynomials -/

noncomputable section

open Langlands.Global

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- Compact bounds on the coefficient vectors, one compact set for each degree. -/
def CompactCoefficientBounds (F : Type u) [Field F] [NumberField F]
    (S : Finset (Place F)) (C : Set (PolynomialTuple F S)) : Prop :=
  ∀ n : ℕ, ∃ K : Set (∀ w : S, placeCompletion F w.val), IsCompact K ∧
    ∀ x ∈ C, (fun w : S => (x w).coeff n) ∈ K

/-- Finiteness of integral diagonal polynomials in the given bounds, and
separation of a finite admissible family from all failures of admissibility
by a clopen condition on the coefficients at one finite place. -/
def AdmissiblePolynomialCutStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (S : Finset (Place F))
    (_harch : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    (v : FinitePlace F) (hv : Sum.inr v ∈ S) (C : Set (PolynomialTuple F S)),
    let w : S := ⟨Sum.inr v, hv⟩
    CompactCoefficientBounds F S C → (∃ d : ℕ, ∀ x ∈ C, (x w).natDegree ≤ d) →
      {p : Polynomial F | localizePolynomial F S p ∈ C ∧ IntegralOutside F S p}.Finite ∧
      ∀ A : Set (Polynomial F), A.Finite → Admissible F S (localizePolynomial F S '' A) →
        ∃ U : Set (ℕ → placeCompletion F w.val), IsClopen U ∧
          (∀ p ∈ A, (fun n => (localizePolynomial F S p w).coeff n) ∈ U) ∧
          Admissible F S {x ∈ C | (fun n => (x w).coeff n) ∈ U}

end Langlands.Stabilization.Geometric
