import Langlands.AlgebraicGeometry.AffineArc
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Specialization in a locally closed subset of affine jet space -/

set_option autoImplicit false
noncomputable section

open Topology

universe u v

namespace Langlands.AffineJet

/-- At a jet of length `N`, the first nonzero coefficient of `D` occurs in degree `d`. -/
def orderLocus {k J : Type*} [Field k] (N : ℕ) (D : MvPolynomial J k) (d : Fin N) :
    Set (space k J N) :=
  {p | let q : PrimeSpectrum (MvPolynomial (J × Fin N) k) := p
       let c := jetPolynomials N (fun _ : Unit => MvPolynomial.map PowerSeries.C D)
       (∀ j : Fin N, j < d → c ((), j) ∈ q.asIdeal) ∧ c ((), d) ∉ q.asIdeal}

/-- The locus of exact order is locally closed and detects the order on arcs
with values in any extension field. -/
def OrderLocusStatement : Prop :=
  ∀ (k J : Type*) [Field k] (N : ℕ) (D : MvPolynomial J k) (d : Fin N),
    IsLocallyClosed (orderLocus N D d) ∧
    ∀ (K : Type*) [Field K] (φ : k →+* K) (a : J → PowerSeries K),
      point φ (truncate N a) ∈ orderLocus N D d ↔
        (MvPolynomial.eval₂ (PowerSeries.C.comp φ) a D).order = ↑d.val

/-- A constructible set is closed in a given locally closed subspace if all
its specializations via valuation rings that stay in the subspace stay in the set. -/
def ValuativeClosedStatement : Prop :=
  ∀ (k : Type u) [Field k] (J : Type v) [Finite J] (N : ℕ) (S Z : Set (space k J N)),
    IsConstructible S → IsLocallyClosed Z → S ⊆ Z →
    (∀ (K : Type (max u v)) [Field K] [IsAlgClosed K] (R : ValuationSubring K)
        (φ : k →+* R) (z : J × Fin N → R),
      point (R.subtype.comp φ) (R.subtype ∘ z) ∈ S →
      point ((IsLocalRing.residue R).comp φ) (IsLocalRing.residue R ∘ z) ∈ Z →
      point ((IsLocalRing.residue R).comp φ) (IsLocalRing.residue R ∘ z) ∈ S) →
    IsClosed (Subtype.val ⁻¹' S : Set Z) ∧ IsLocallyClosed S

end Langlands.AffineJet
